use crate::core::*;
use crate::memory::*;
use std::sync::{Arc, atomic::{AtomicU32, Ordering}};
use arc_swap::ArcSwap;
use rustc_hash::FxHashMap as HashMap;
use once_cell::sync::Lazy;
use crate::prover::NUM_JOBS;
use crate::heuristic::weight;
use thread_local_collect::tlm::probed::{Control, Holder};
use std::thread::ThreadId;

/// Tracks the number of DFS node visits performed, for debugging.
pub static STEP_COUNT: AtomicU32 = AtomicU32::new(0);

/// Global map from metavariable bucket to `MetaStats`. 
pub static META_MAP: Lazy<ArcSwap<HashMap<usize, MetaStats>>> = Lazy::new(|| ArcSwap::from_pointee(HashMap::default()));
pub static META_CONTROL: Lazy<Control<HashMap<usize, MetaStats>, HashMap<usize, MetaStats>>> = 
    Lazy::new(|| Control::new(&LOCAL_META_MAP, HashMap::default(), HashMap::default, meta_op));

/// Global map from assignment bucket to `AssignmentStats`
pub static ASSIGNMENT_MAP: Lazy<ArcSwap<HashMap<usize, AssignmentStats>>> = Lazy::new(|| ArcSwap::from_pointee(HashMap::default()));
pub static ASSIGNMENT_CONTROL: Lazy<Control<HashMap<usize, AssignmentStats>, HashMap<usize, AssignmentStats>>> = 
    Lazy::new(|| Control::new(&LOCAL_ASSIGNMENT_MAP, HashMap::default(), HashMap::default, assignment_op));


thread_local! {
    /// Local maps where statistics are tabulated. These will be periodically accumulated into the global maps. 
    pub static LOCAL_META_MAP: Holder<HashMap<usize, MetaStats>, HashMap<usize, MetaStats>> = Holder::new();
    pub static LOCAL_ASSIGNMENT_MAP: Holder<HashMap<usize, AssignmentStats>, HashMap<usize, AssignmentStats>> = Holder::new();
}

/// Reduce operation for `LOCAL_META_MAP`s.  
pub fn meta_op(data: HashMap<usize, MetaStats>, acc: &mut HashMap<usize, MetaStats>, _: ThreadId) {
    for (key, stats) in data {
        acc.entry(key).or_insert_with(MetaStats::new).add(stats);
    }
}

/// Reduce operation for `LOCAL_ASSIGNMENT_MAP`s.  
pub fn assignment_op(data: HashMap<usize, AssignmentStats>, acc: &mut HashMap<usize, AssignmentStats>, _: ThreadId) {
    for (key, stats) in data {
        acc.entry(key).or_insert_with(AssignmentStats::new).add(stats);
    }
}

/// The information that may be used to select the next metavariable to refine. 
pub struct MetaInfo {
    pub meta: W<Meta>,
    pub has_rigid_equation: bool,
    pub bin: usize,
    /// The `MetaStats` for `bin`.
    pub current_stats: MetaStats,
    /// The sum of `stats` for all possible future bins of this metavariable. 
    pub future_stats: MetaStats
}

impl MetaInfo {
    /// Collect the information of a metavaraible. 
    pub fn new(meta: W<Meta>) -> Self {
        let has_rigid_equation = meta.borrow().constraints.iter().any(|c| c.rigid());
        // Bins are keyed by the index of the goal, with the low bit for `has_rigid_equation`.
        let goal = meta.borrow().typ.as_ref().unwrap().0.borrow().index;
        let bin = goal << 1 | has_rigid_equation as usize;
        let current_stats = META_MAP.load().get(&bin).map(|x| x.clone()).unwrap_or_else(MetaStats::new);
        let mut future_stats = if has_rigid_equation { MetaStats::new() } else {
            let rigid_bin = goal << 1 | 1;
            META_MAP.load().get(&rigid_bin).map(|x| x.clone()).unwrap_or_else(MetaStats::new)
        };
        future_stats.add(current_stats.clone());

        MetaInfo { meta, has_rigid_equation, bin, current_stats, future_stats }
    }
}

/// Tracks various statistics of a metavariable.
/// `lifetime` values accumulate from metavariable creation to deletion.
/// `dfs` values accumulate over the DFS subtree rooted when the metavariable is next.
/// `assignment` values accumulate over the DFS subtree after the metavariable is given an assignment.
#[derive(Clone)]
pub struct SearchInfo {
    pub steps: u32,
    pub completed: bool
}

impl SearchInfo {
    /// The `SearchInfo` of a new metavariable.
    pub fn new_branch() -> Self {
        SearchInfo { steps: 0, completed: false }
    }

    pub fn new_meta() -> Self {
        SearchInfo { steps: 1, completed: true }
    }

    /// Add `info` into `self`.
    pub(crate) fn add_branch(&mut self, info: &SearchInfo) {
        self.steps += info.steps;
        self.completed = self.completed || info.completed;
    }

    pub fn add_arg(&mut self, info: &SearchInfo) {
        self.steps += info.steps;
        self.completed = self.completed && info.completed;
    }
}

/// Statistics for a metavariable bin. 
#[derive(Clone, Debug)]
pub struct MetaStats {
    pub steps: f64,
    pub completed_count: u32,

    pub attempts: u32,
    pub failures: u32,
    /// The frames of this round that tried every element, and the sum of their utilities.
    pub frames: u32,
    pub utility: f64
}

impl MetaStats {
    /// `MetaStats` with no information. 
    pub fn new() -> Self {
        MetaStats { steps: 0.0, attempts: 0, failures: 0, frames: 0, utility: 0.0, completed_count: 0 }
    }

    /// Add the metavariable lifetime `info` to the statistics.
    pub fn accumulate(&mut self, info: &SearchInfo, unknown: bool, utility: Option<f64>) {
        self.attempts += 1;
        self.steps += info.steps as f64;
        if info.completed {
            self.completed_count += 1;
        }
        if !unknown {
            self.failures += 1;
        }
        if let Some(utility) = utility {
            self.frames += 1;
            self.utility += utility;
        }
    }
    
    /// Add `stats` into `self`.
    pub fn add(&mut self, stats: MetaStats) {
        self.steps += stats.steps;
        self.attempts += stats.attempts;
        self.failures += stats.failures;
        self.frames += stats.frames;
        self.utility += stats.utility;
        self.completed_count += stats.completed_count;
    }
}

/// The information that may be used to determine the entropy of an assignment. 
pub struct AssignmentInfo {
    pub meta: W<Meta>,
    pub constraints_generated: usize,
    pub had_rigid_equation: bool,
    pub has_rigid_type: bool,
    bin: usize,
    pub stats: AssignmentStats,
    /// The model's weight of the assigned premise for the goal: its share of the frame's fuel.
    pub weight: f64
}

impl AssignmentInfo {
    /// Collect the information of an assignment. 
    pub fn new(meta: W<Meta>) -> Self {
        let constraints_generated = meta.borrow().assignment.as_ref().unwrap().changes.len();
        let had_rigid_equation = meta.borrow().had_rigid_equation;
        let has_rigid_type = meta.borrow().assignment.as_ref().unwrap().has_rigid_type;
        // Bins are keyed by the indices of the goal and the assigned premise, with the low bit for `has_rigid_type`.
        let goal = meta.borrow().typ.as_ref().unwrap().0.clone();
        let premise = meta.borrow().assignment.as_ref().unwrap().decl.clone();
        let bin = goal.borrow().index << 33 | premise.borrow().index << 1 | has_rigid_type as usize;
        let stats = ASSIGNMENT_MAP.load().get(&bin).map(|x| x.clone()).unwrap_or_else(AssignmentStats::new);
        let weight = weight(&goal, &premise);

        AssignmentInfo { meta, constraints_generated, had_rigid_equation, has_rigid_type, bin, stats, weight }
    }

    /// Adds new statistics information to the original `bin` of this assignment.
    pub fn log(&self, completion_share: bool, ever_completed: bool) {
        ASSIGNMENT_CONTROL.with_data_mut(|map| 
            map.entry(self.bin).or_insert_with(AssignmentStats::new).accumulate(completion_share, ever_completed));
    }
}

/// Statistics for an assignment bin. 
#[derive(Clone)]
pub struct AssignmentStats {
    pub count: u32,
    pub completion_count: u32,
    pub completion_share: u32,
    pub bushiness: f64
}

impl AssignmentStats {
    /// `AssignmentStats` with no information.
    pub fn new() -> Self {
        AssignmentStats { count: 0, completion_count: 0, completion_share: 0, bushiness: 0.0 }
    }

    /// Add the `result` from the DFS subtree to the statistics.
    fn accumulate(&mut self, completion_share: bool, ever_completed: bool) {
        self.count += 1;
        // self.bushiness += result.unknown_count as f64 / (result.steps + result.unknown_count) as f64;
        if ever_completed {
            self.completion_count += 1;
            if completion_share {
                self.completion_share += 1;
            }
        }
    }
    
    /// Add `stats` into `self`.
    pub fn add(&mut self, stats: AssignmentStats) {
        self.count += stats.count;
        self.completion_count += stats.completion_count;
        self.completion_share += stats.completion_share;
        self.bushiness += stats.bushiness;
    }
}

/// Publish the statistics to the global maps. Utility is measured afresh each round.
pub fn publish() {
    META_CONTROL.take_tls();
    let mut stats = META_CONTROL.take_acc(HashMap::default());
    META_MAP.store(Arc::new(stats.clone()));
    for stats in stats.values_mut() { (stats.frames, stats.utility) = (0, 0.0) }
    META_CONTROL.take_acc(stats);
    ASSIGNMENT_MAP.store(Arc::new(ASSIGNMENT_CONTROL.probe_tls()));
}

/// Reset all statistics information.
pub fn reset() {
    // If we are not careful to only keep one instance of Canonical running, the following line may hang.
    STEP_COUNT.store(0, Ordering::Release);
    META_CONTROL.take_tls();
    META_CONTROL.take_acc(HashMap::default());
    META_MAP.store(Arc::new(HashMap::default()));
    ASSIGNMENT_CONTROL.take_tls();
    ASSIGNMENT_CONTROL.take_acc(HashMap::default());
    ASSIGNMENT_MAP.store(Arc::new(HashMap::default()));
    NUM_JOBS.store(0, Ordering::Release);
}