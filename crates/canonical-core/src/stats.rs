use crate::core::*;
use crate::memory::*;
use std::sync::{Arc, atomic::{AtomicU32, Ordering}};
use arc_swap::ArcSwap;
use rustc_hash::FxHashMap as HashMap;
use once_cell::sync::Lazy;
use crate::prover::NUM_JOBS;
use crate::independence::independent;
use thread_local_collect::tlm::probed::{Control, Holder};
use std::thread::ThreadId;

/// Tracks the number of DFS node visits performed, for debugging.
pub static STEP_COUNT: AtomicU32 = AtomicU32::new(0);

/// Global map from metavariable bucket to `MetaStats`. 
pub static META_MAP: Lazy<ArcSwap<HashMap<usize, MetaStats>>> = Lazy::new(|| ArcSwap::from_pointee(HashMap::default()));
pub static META_CONTROL: Lazy<Control<HashMap<usize, MetaStats>, HashMap<usize, MetaStats>>> = 
    Lazy::new(|| Control::new(&LOCAL_META_MAP, HashMap::default(), HashMap::default, meta_op));


thread_local! {
    /// Local maps where statistics are tabulated. These will be periodically accumulated into the global maps. 
    pub static LOCAL_META_MAP: Holder<HashMap<usize, MetaStats>, HashMap<usize, MetaStats>> = Holder::new();
}

/// Reduce operation for `LOCAL_META_MAP`s.  
pub fn meta_op(data: HashMap<usize, MetaStats>, acc: &mut HashMap<usize, MetaStats>, _: ThreadId) {
    for (key, stats) in data {
        acc.entry(key).or_insert_with(MetaStats::new).add(stats);
    }
}

pub static WEIGHTS: Lazy<ArcSwap<Vec<Vec<f32>>>> = Lazy::new(|| ArcSwap::from_pointee(Vec::new()));

pub fn reset_weights() {
    WEIGHTS.store(Arc::new(Vec::new()));
}

pub fn weight(goal: &W<Decl>, premise: &W<Decl>) -> f64 {
    WEIGHTS.load().get(goal.borrow().index)
        .and_then(|row| row.get(premise.borrow().index))
        .map_or(1.0, |w| *w as f64)
}

/// Smoothly transitions between `prior` and `a / b` as `b` increases to `breakpoint`.
pub fn div(a: f64, b: f64, prior: f64, breakpoint: f64) -> f64 {
    if b < breakpoint / 2.0 { return prior }
    if b > breakpoint { return a / b }
    let amount = 2.0 * b / breakpoint - 1.0;
    return prior * (1.0 - amount) + (a / b) * amount;
}

/// The information that may be used to select the next metavariable to refine. 
pub struct MetaInfo {
    pub meta: W<Meta>,
    pub has_rigid_equation: bool,
    pub bin: usize,
    /// The `MetaStats` for `bin`.
    pub current_stats: MetaStats
}

impl MetaInfo {
    /// Collect the information of a metavaraible. 
    pub fn new(meta: W<Meta>) -> Self {
        let has_rigid_equation = meta.borrow().constraints.iter().any(|c| c.rigid());
        // Bins are keyed by the index of the goal, with the low bit for `has_rigid_equation`.
        let goal = meta.borrow().typ.as_ref().unwrap().0.borrow().index;
        let bin = goal << 1 | has_rigid_equation as usize;
        let current_stats = META_MAP.load().get(&bin).map(|x| x.clone()).unwrap_or_else(MetaStats::new);
        MetaInfo { meta, has_rigid_equation, bin, current_stats }
    }

    /// The negative log of the average share of mass that a frame of this goal leaves.
    pub fn utility(&self) -> f64 {
        -div(self.current_stats.utility, self.current_stats.frames as f64, 0.1, 10.0).ln()
    }

    /// The entropy of an unassigned metavariable: the fuel that a solution of its frame costs,
    /// over the share of its frames that have one. One with a rigid equation, or in the type
    /// of another metavariable, is left to its equation.
    pub fn difficulty(&self) -> f64 {
        if self.has_rigid_equation || !independent(&self.meta) { return 1.0 }
        let stats = &self.current_stats;
        let cost = div(stats.cost, stats.solved as f64, 10f64.ln(), 100.0).exp();
        let solved = div(stats.solved as f64, stats.dropped as f64, 1.0, 100.0).max(1e-3);
        (cost / solved).clamp(1.0, 1000.0)
    }
}

/// Tracks various statistics of a metavariable.
/// `lifetime` values accumulate from metavariable creation to deletion.
/// `dfs` values accumulate over the DFS subtree rooted when the metavariable is next.
/// `assignment` values accumulate over the DFS subtree after the metavariable is given an assignment.
#[derive(Clone)]
pub struct SearchInfo {
    pub steps: u32
}

impl SearchInfo {
    /// The `SearchInfo` of a new metavariable.
    pub fn new_branch() -> Self {
        SearchInfo { steps: 0 }
    }

    pub fn new_meta() -> Self {
        SearchInfo { steps: 1 }
    }

    /// Add `info` into `self`.
    pub(crate) fn add_branch(&mut self, info: &SearchInfo) {
        self.steps += info.steps;
    }

    pub fn add_arg(&mut self, info: &SearchInfo) {
        self.steps += info.steps;
    }
}

/// Statistics for a metavariable bin. 
#[derive(Clone, Debug)]
pub struct MetaStats {
    /// The frames that tried every element, and the sum of the share of mass that each leaves.
    pub frames: u32,
    pub utility: f64,
    /// The frames dropped, those with a solution, and the sum of the log costs of these.
    pub dropped: u32,
    pub solved: u32,
    pub cost: f64
}

impl MetaStats {
    /// `MetaStats` with no information. 
    pub fn new() -> Self {
        MetaStats { frames: 0, utility: 0.0, dropped: 0, solved: 0, cost: 0.0 }
    }

    /// Add a frame that tried every element, with its `utility`.
    pub fn accumulate(&mut self, utility: f64) {
        self.frames += 1;
        self.utility += (-utility).exp();
    }

    /// Add a frame as it is dropped, with the `cost` of its cheapest solution.
    pub fn retire(&mut self, cost: f64) {
        self.dropped += 1;
        if cost.is_finite() {
            self.solved += 1;
            self.cost += cost.ln();
        }
    }
    
    /// Add `stats` into `self`.
    pub fn add(&mut self, stats: MetaStats) {
        self.frames += stats.frames;
        self.utility += stats.utility;
        self.dropped += stats.dropped;
        self.solved += stats.solved;
        self.cost += stats.cost;
    }
}

/// The information that may be used to determine the entropy of an assignment. 
pub struct AssignmentInfo {
    pub meta: W<Meta>,
    pub constraints_generated: usize,
    pub had_rigid_equation: bool,
    /// The model's weight of the assigned premise for the goal: its share of the frame's fuel.
    pub weight: f64
}

impl AssignmentInfo {
    /// Collect the information of an assignment. 
    pub fn new(meta: W<Meta>) -> Self {
        let constraints_generated = meta.borrow().assignment.as_ref().unwrap().changes.len();
        let had_rigid_equation = meta.borrow().had_rigid_equation;
        let goal = meta.borrow().typ.as_ref().unwrap().0.clone();
        let premise = meta.borrow().assignment.as_ref().unwrap().decl.clone();
        let weight = weight(&goal, &premise);

        AssignmentInfo { meta, constraints_generated, had_rigid_equation, weight }
    }
}

/// Reset all statistics information.
pub fn reset() {
    // If we are not careful to only keep one instance of Canonical running, the following line may hang.
    STEP_COUNT.store(0, Ordering::Release);
    META_CONTROL.take_tls();
    META_CONTROL.take_acc(HashMap::default());
    META_MAP.store(Arc::new(HashMap::default()));
    NUM_JOBS.store(0, Ordering::Release);
}