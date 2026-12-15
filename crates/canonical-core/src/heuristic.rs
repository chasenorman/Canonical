use crate::stats::*;
use crate::core::Decl;
use crate::memory::W;
use arc_swap::ArcSwap;
use once_cell::sync::Lazy;
use std::sync::Arc;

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

impl MetaInfo {
    /// The negative log of the average share of mass that a frame of this goal leaves.
    pub fn utility(&self) -> f64 {
        -div(self.current_stats.utility, self.current_stats.frames as f64, 0.1, 10.0).ln()
    }

    /// The entropy of an unassigned metavariable: the fuel that a solution of its frame costs,
    /// over the share of its frames that have one.
    pub fn difficulty(&self) -> f64 {
        if self.has_rigid_equation { return 1.0 }
        let stats = &self.current_stats;
        // `current_stats` is of the non-rigid bin alone, `future_stats` of both.
        let prob_non_rigid = div(stats.attempts as f64, self.future_stats.attempts as f64, 1.0, 100.0);
        let cost = div(stats.cost, stats.solved as f64, 10f64.ln(), 100.0).exp();
        let solved = div(stats.solved as f64, stats.dropped as f64, 1.0, 100.0).max(1e-3);

        // We take the weighted average of 1 and the cost of a solution,
        // weighted by the probability that this metavariable obtains a rigid equation.
        ((1.0 - prob_non_rigid) + prob_non_rigid * cost / solved).clamp(1.0, 1000.0)
    }
}