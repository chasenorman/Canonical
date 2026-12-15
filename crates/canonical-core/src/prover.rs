use crate::core::*;
use crate::memory::*;
use crate::stats::*;
use rayon::prelude::*;
use std::sync::atomic::{Ordering, AtomicBool, AtomicUsize};
use std::sync::Arc;
use std::ops::ControlFlow;
use crate::independence::{split, Component};

/// The number of Rayon jobs yet to be completed.
pub static NUM_JOBS: AtomicUsize = AtomicUsize::new(0);

pub struct Frame {
    domain: Vec<Assignment>,
    total_weight: f64,
    pub steps: u32,
    pub component: Component,
    fuel: f64,
    extra_entropy: f64,
    parent: Option<W<Frame>>,
    depth: usize,
    unknown: bool,
    entropy_gain: f64,
    solution_entropy: f64,
    solutions: Vec<Solution>,
    pub children: Option<Vec<S<Frame>>>
}

pub struct Solution {
    meta: W<Meta>,
    assignment: Assignment,
    children: Vec<Vec<Solution>>
}

impl Solution {
    fn terms(&self) -> usize {
        let mut terms = 1;
        for solutions in &self.children {
            let mut choices = 0;
            for solution in solutions { choices += solution.terms() }
            terms *= choices;
        }
        terms
    }
}

pub struct Run {
    pub flag: AtomicBool,
    pub parent: Option<Arc<Run>>
}

impl Run {
    pub fn new(parent: Option<Arc<Run>>) -> Arc<Run> {
        Arc::new(Run { flag: AtomicBool::new(true), parent })
    }

    pub fn get(&self) -> bool {
        self.flag.load(Ordering::Relaxed) && self.parent.as_ref().is_none_or(|run| run.get())
    }
}

pub struct Prover {
    pub meta: S<Meta>,
    root: S<Frame>,
    pub search_root: W<Frame>,
    pub run: Arc<Run>,
    pub leaves: Vec<W<Frame>>,
    pub completed: Vec<W<Frame>>,
    decl: W<Decl>,
    _owned_linked: Vec<S<Linked>>
}

impl Frame {
    fn new(component: Component, parent: Option<W<Frame>>) -> Self {
        let depth = parent.as_ref().map_or(0, |parent| parent.borrow().depth + 1);
        Frame { total_weight: 0.0, component, fuel: 0.0, extra_entropy: 0.0, parent, depth, domain: Vec::new(), steps: 0, children: None, unknown: false, entropy_gain: f64::INFINITY, solution_entropy: f64::INFINITY, solutions: Vec::new() }
    }

    pub fn initialize(&mut self, fuel: f64, extra_entropy: f64) {
        self.fuel = fuel;
        self.extra_entropy = extra_entropy;
    }

    pub fn compute_domain(&mut self) {
        let mut domain = Vec::new();
        let mut total_weight = 0.0;
        for (db, linked) in self.component.next.meta.borrow().gamma.iter_unify(
            self.component.next.meta.borrow().typ.as_ref().unwrap().0.clone()) {
            let attempt = test(db, linked, self.component.next.meta.clone());
            if let Some(Some(result)) = attempt {
                total_weight += result.weight;
                domain.push(result);
            }
        }
        domain.reverse();
        self.total_weight = total_weight;
        self.domain = domain;
    }

    /// Construct the assignment with this `head`.
    fn element(&self, head: DeBruijnIndex) -> Assignment {
        let meta = self.component.next.meta.clone();
        let linked = meta.borrow().gamma.sub_es(head.0).linked.unwrap();
        test(head, linked, meta).unwrap().unwrap()
    }

    fn terms(&self) -> usize {
        let mut terms = 0;
        for solution in &self.solutions { terms += solution.terms() }
        if let Some(children) = &self.children {
            let mut assigned = 1;
            for child in children { assigned *= child.borrow().terms() }
            terms += assigned;
        }
        terms
    }

    fn prune(&self) -> bool {
        return self.fuel < self.component.meta_entropy + self.extra_entropy;
    }

    fn log(&self) {
        if self.domain.is_empty() {
            META_CONTROL.with_data_mut(|map|
                map.entry(self.component.next.bin).or_insert_with(MetaStats::new).accumulate(0.75 * self.entropy_gain));
        }
    }

    fn weigh(&mut self, entropy: f64) {
        let gain = (entropy.max(1.0) / self.component.meta_entropy).ln();
        let args = &self.component.next.meta.borrow().assignment.as_ref().unwrap().args;
        let best = args.iter().map(|arg| MetaInfo::new(arg.downgrade()).priority()).reduce(f64::max);
        self.entropy_gain = self.entropy_gain.min(gain + best.unwrap_or(0.0));
    }
}

pub enum Outcome {
    Solved,
    Exhausted,
    Interrupted
}

impl Prover {
    /// Creates a new Prover for the specified `Decl`.
    pub fn new(decl: W<Decl>, run: Arc<Run>) -> Self {
        let gamma = decl.borrow().typ.as_ref().unwrap().borrow().gamma.clone();
        let entry = &gamma.linked.as_ref().unwrap().borrow().node.entry;
        let node = Node {
            entry: Entry { params_id: entry.params_id, lets_id: entry.lets_id, subst: None,
                context: Some(Type(decl.clone(), gamma.clone()))},
            bindings: gamma.linked.as_ref().unwrap().borrow().node.bindings.clone()
        };
        let mut owned_linked = Vec::new();
        let es = ES::new().append(node, &mut owned_linked);
        let ty = Type(decl.clone(), es);
        let meta = S::new(Meta::new(ty));

        let root = S::new(Frame::new(Component {
            unassigned: vec![meta.downgrade()], next: MetaInfo::new(meta.downgrade()), meta_entropy: 0.0,
        }, None));

        Prover {
            leaves: vec![root.downgrade()],
            completed: Vec::new(),
            search_root: root.downgrade(),
            root, run,
            meta, decl, _owned_linked: owned_linked
        }
    }

    pub fn assign(&mut self, mut frame: W<Frame>, assn: Assignment) -> Vec<S<Frame>> {
        let mut unassigned = frame.borrow().component.unassigned.clone();
        unassigned.retain(|m| *m != frame.borrow().component.next.meta);
        unassigned.extend(assn.args.iter().map(|x| x.downgrade()));
        let fuel =  frame.borrow().fuel * (assn.weight / frame.borrow().total_weight);
        let extra_entropy =  frame.borrow().extra_entropy;
        frame.borrow_mut().component.next.meta.borrow_mut().assign(assn);

        let components = split(&unassigned);
        let sum: f64 = components.iter().map(|p| p.meta_entropy).sum();
        frame.borrow_mut().weigh(sum);

        let mut children = Vec::new();
        for component in components {
            let entropy = extra_entropy + sum - component.meta_entropy;
            let mut child_frame = Frame::new(component, Some(frame.clone()));
            child_frame.initialize(fuel, entropy);
            let child = S::new(child_frame);
            children.push(child);
        }
        return children;
    }

    pub fn get_term(&self) -> Term {
        Term { base: self.meta.downgrade(), es: self.meta.borrow().gamma.clone() }
    }

    fn round(&mut self, fuel: f64, verbose: bool) {
        if verbose { println!("entropy (log): {}", (fuel as f32).ln_1p()); }
        let mut root = self.search_root.clone();
        self.leaves = vec![root.clone()];
        root.borrow_mut().unknown = false;
        root.borrow_mut().solutions.clear();
        root.borrow_mut().initialize(fuel, 0.0);
        root.borrow_mut().compute_domain();
    }

    pub fn prove(&mut self, count: usize, verbose: bool) -> Vec<Solution> {
        reset();
        self.run.flag.store(true, Ordering::Relaxed);
        let mut fuel = 1e4;
        let mut root = self.search_root.clone();
        // The solutions of the previous round.
        let mut solutions = Vec::new();
        let mut terms = 0;
        self.round(fuel, verbose);
        loop {
            match self.dfs(((fuel as f32).ln_1p()*4.0) as usize) {
                // Too few terms: search the rest of a completed frame's domain.
                Outcome::Solved if root.borrow().terms() < count => {
                    let frame = self.completed.pop().unwrap();
                    self.backtrack(frame);
                }
                // Cut off by fuel: begin the next round.
                Outcome::Exhausted if root.borrow().unknown => {
                    terms = root.borrow().terms();
                    solutions = root.borrow_mut().solutions.drain(..).collect();
                    fuel *= 3.0;
                    META_MAP.store(Arc::new(META_CONTROL.probe_tls()));
                    self.round(fuel, verbose);
                }
                // Enough terms, interrupted, or exhausted: there is no further term at any depth.
                _ => break
            }
        }
        // Record the solutions in place, and return those of the round with more terms.
        self.backtrack(root.clone());
        self.leaves.clear();
        if root.borrow().terms() >= terms { solutions = root.borrow_mut().solutions.drain(..).collect() }
        solutions
    }

    pub fn restore(&mut self, frames: &mut Vec<W<Frame>>, solutions: &mut Vec<Vec<Solution>>, done: &mut dyn FnMut(&mut Prover) -> ControlFlow<()>) -> ControlFlow<()> {
        let (Some(mut frame), Some(first)) = (frames.pop(), solutions.pop()) else { return done(self) };
        let rest = frames.len();
        let mut tried = Vec::new();
        for Solution { mut meta, assignment, children } in first {
            frame.borrow_mut().component.next = MetaInfo::new(meta.clone());
            let assigned = self.assign(frame.clone(), assignment);
            // The children of this element are assigned before the frames that remain.
            for child in &assigned { frames.push(child.downgrade()) }
            solutions.extend(children);
            if assigned.is_empty() { self.completed.push(frame.clone()) }
            frame.borrow_mut().children = Some(assigned);
            self.restore(frames, solutions, done)?;
            // Take the element back, with its children.
            frames.truncate(rest);
            let children = solutions.split_off(rest);
            self.completed.retain(|f| *f != frame);
            frame.borrow_mut().children = None;
            let assignment = meta.borrow_mut().unassign();
            tried.push(Solution { meta, assignment, children });
        }
        frames.push(frame);
        solutions.push(tried);
        ControlFlow::Continue(())
    }

    pub fn backtrack(&mut self, mut parent: W<Frame>) {
        // Post-condition:
        // 1) All frames with frame.parent as an ancestor are unassigned and dropped
        // 2) frame.parent is unassigned and added back to self.leaves
        let frame = parent.borrow_mut();
        if let Some(children) = &frame.children {
            let mut solutions = Vec::new();
            // The cost of the cheapest solution of every child.
            let mut cost = 1.0;
            for child in children {
                self.backtrack(child.downgrade());
                cost *= child.borrow().solution_entropy;
                META_CONTROL.with_data_mut(|map| map.entry(child.borrow().component.next.bin)
                    .or_insert_with(MetaStats::new).retire(child.borrow().solution_entropy));
                solutions.push(child.downgrade().borrow_mut().solutions.drain(..).collect::<Vec<_>>());
                frame.steps += child.borrow().steps;

                // By our post-condition, child will now be unassigned and added to
                // self.leaves, so we should remove it from self.leaves. We
                // could do away with this (except for the leaf nodes) by making
                // a backtrack_helper function that strictly does unassigning
                // and only add back to self.leaves in the main backtrack
                // function. However, one main assumption is that self.leaves is
                // usually very small, so this isn't too pressing.
                if let Some(i) = self.leaves.iter().position(|f| f.points_to(child)) {
                    self.leaves.swap_remove(i);
                }
            }

            let assignment = frame.component.next.meta.borrow_mut().unassign();
            // The element is solved by any choice of a solution for each child.
            if solutions.iter().all(|solutions| !solutions.is_empty()) {
                frame.solution_entropy = frame.solution_entropy.min(cost * frame.total_weight / assignment.weight);
                frame.solutions.push(Solution { meta: frame.component.next.meta.clone(), assignment, children: solutions });
            }
            frame.steps += 1;
            frame.children = None;
            self.completed.retain(|f| *f != parent);
            self.leaves.push(parent);
        }
    }

    fn parallelize(&self, frame: &Frame, max_depth: usize) -> bool {
        let jobs = NUM_JOBS.load(Ordering::Relaxed);
        let rich = frame.depth + 4 < max_depth && frame.fuel > 1e6 * (frame.component.meta_entropy + frame.extra_entropy);
        jobs < 100 && frame.domain.len() > 2 && (rich || frame.steps as usize > 100 * (jobs + 1))
    }

    fn try_assign(&mut self, mut frame: W<Frame>, assn: Assignment) -> Option<Vec<S<Frame>>> {
        let children = self.assign(frame.clone(), assn);
        if children.iter().any(|x| x.borrow().prune()) {
            frame.borrow_mut().component.next.meta.borrow_mut().unassign();
            frame.borrow_mut().steps += 1;
            frame.borrow_mut().unknown = true;
            return None
        }
        Some(children)
    }

    fn parallel_step(&mut self, mut frame: W<Frame>, max_depth: usize) {
        // The first prover to solve clears `run`, which stops the others.
        let run = Run::new(Some(self.run.clone()));
        let mut provers = Vec::new();
        let mut domain = Vec::new();
        domain.append(&mut frame.borrow_mut().domain);
        let mut elements = Vec::new();
        for assn in domain {
            if let Some(children) = self.try_assign(frame.clone(), assn) {
                frame.borrow_mut().children = Some(children);
                // A copy on fresh memory that searches under the copy of `frame`.
                let mut prover = Self::new(self.decl.clone(), run.clone());
                prover.leaves.clear();
                prover.replay(prover.root.downgrade(), self.root.downgrade(), Some(&frame));
                provers.push(prover);
                frame.borrow_mut().children = None;
                elements.push(frame.borrow_mut().component.next.meta.borrow_mut().unassign());
            }
        }

        NUM_JOBS.fetch_add(provers.len(), Ordering::Relaxed);
        let outcomes: Vec<Outcome> = provers.par_iter_mut().map(|prover| {
            let mut outcome = prover.dfs(max_depth);
            // A prover that solves after the first is considered interrupted.
            if matches!(outcome, Outcome::Solved) && !run.flag.swap(false, Ordering::Relaxed) { 
                outcome = Outcome::Interrupted 
            }
            NUM_JOBS.fetch_sub(1, Ordering::Relaxed);
            outcome
        }).collect();

        for (i, element) in elements.into_iter().enumerate() {
            let root = provers[i].search_root.borrow();
            match outcomes[i] {
                Outcome::Solved => self.replay(frame.clone(), provers[i].search_root.clone(), None),
                Outcome::Exhausted => frame.borrow_mut().unknown |= root.unknown,
                Outcome::Interrupted => frame.borrow_mut().domain.push(element)
            }
            frame.borrow_mut().steps += root.steps;
        }
        if frame.borrow().children.is_none() { self.leaves.push(frame) }
    }

    fn step(&mut self, mut frame: W<Frame>, max_depth: usize) -> bool {
        if frame.borrow().depth >= max_depth { frame.borrow_mut().unknown = true; return false }
        if self.parallelize(frame.borrow(), max_depth) { self.parallel_step(frame, max_depth); return true }
        let Some(assn) = frame.borrow_mut().domain.pop() else { return false };
        let Some(mut children) = self.try_assign(frame.clone(), assn) else {
            self.leaves.push(frame);
            return true;
        };
        for child in children.iter_mut() {
            child.borrow_mut().compute_domain();
            self.leaves.push(child.downgrade());
        }
        if children.is_empty() { self.completed.push(frame.clone()) }
        frame.borrow_mut().children = Some(children);
        true
    }

    fn select_leaf(&self) -> Option<usize> {
        for (i, frame) in self.leaves.iter().enumerate() {
            if frame.borrow().component.next.has_rigid_equation { return Some(i); }
        }

        let mut best = None;
        let mut best_share = f64::NEG_INFINITY;
        for (i, frame) in self.leaves.iter().enumerate() {
            let frame = frame.borrow();
            let share = frame.component.meta_entropy / (frame.fuel - frame.extra_entropy);
            if share > best_share {
                best_share = share;
                best = Some(i);
            }
        }
        best
    }

    fn dfs(&mut self, max_depth: usize) -> Outcome {
        while self.run.get() {
            let Some(index) = self.select_leaf() else { return Outcome::Solved };

            let frame = self.leaves.swap_remove(index);
            if !self.step(frame.clone(), max_depth) { 
                if frame == self.search_root { return Outcome::Exhausted }
                frame.borrow().log();
                let mut parent = frame.borrow().parent.clone().unwrap();
                parent.borrow_mut().unknown |= frame.borrow().unknown;
                if frame.borrow().solutions.is_empty() || parent.borrow().children.as_ref().unwrap().iter()
                    .all(|child| child.borrow().children.is_none() && child.borrow().domain.is_empty()) {
                    self.backtrack(parent);
                }
            }
        }
        self.backtrack(self.search_root.clone());
        Outcome::Interrupted
    }

    fn replay(&mut self, mut new_frame: W<Frame>, orig_frame: W<Frame>, mut search_root: Option<&W<Frame>>) {
        if search_root == Some(&orig_frame) {
            self.search_root = new_frame.clone();
            search_root = None;
        }
        // Components list their metavariables in the same order in both trees.
        let orig_meta = orig_frame.borrow().component.next.meta.clone();
        let i = orig_frame.borrow().component.unassigned.iter().position(|m| *m == orig_meta).unwrap();
        let meta = new_frame.borrow().component.unassigned[i].clone();
        new_frame.borrow_mut().component.next = MetaInfo::new(meta.clone());
        new_frame.borrow_mut().initialize(orig_frame.borrow().fuel, orig_frame.borrow().extra_entropy);
        new_frame.borrow_mut().total_weight = orig_frame.borrow().total_weight;

        // An unassigned frame is a frontier leaf: nothing to replay.
        let Some(orig_children) = &orig_frame.borrow().children else {
            if search_root.is_none() {
                new_frame.borrow_mut().compute_domain();
                self.leaves.push(new_frame);
            }
            return
        };

        let assn = new_frame.borrow().element(orig_meta.borrow().assignment.as_ref().unwrap().head);
        
        if search_root.is_none() {
            for assignment in &orig_frame.borrow().domain {
                let element = new_frame.borrow().element(assignment.head);
                new_frame.borrow_mut().domain.push(element);
            }
        }

        // Replay the assignment: `split` yields the child frames in the original order.
        let children = self.assign(new_frame.clone(), assn);
        // Under the search root, the frame keeps its cutoff, and its children their statistics.
        if search_root.is_none() {
            new_frame.borrow_mut().unknown |= orig_frame.borrow().unknown;
            for i in 0..children.len() {
                children[i].downgrade().borrow_mut().steps = orig_children[i].borrow().steps;
                children[i].downgrade().borrow_mut().entropy_gain = orig_children[i].borrow().entropy_gain;
            }
            if children.is_empty() { self.completed.push(new_frame.clone()) }
        }
        for i in 0..children.len() {
            self.replay(children[i].downgrade(), orig_children[i].downgrade(), search_root);
        }
        new_frame.borrow_mut().children = Some(children);
    }
}

unsafe impl Send for Prover {}
unsafe impl Sync for Prover {}
