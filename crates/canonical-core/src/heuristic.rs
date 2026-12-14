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

/// The share of the utility of an argument that counts toward its element.
pub const FORESIGHT: f64 = 0.75;

impl MetaInfo {
    /// The average utility of the frames of this goal last round.
    pub fn utility(&self) -> f64 {
        div(self.current_stats.utility, self.current_stats.frames as f64, 10f64.ln(), 10.0)
    }

    /// The entropy of an unassigned metavariable.
    pub fn difficulty(&self) -> f64 {
        if self.has_rigid_equation { return 1.0 }
        
        // stats consists of only non-rigid while search_stats contains both.
        let prob_non_rigid = div(self.current_stats.attempts as f64, self.future_stats.attempts as f64, 1.0, 100.0);
        let steps_per_completion = div(self.current_stats.steps as f64, self.current_stats.completed_count as f64, 10.0, 100.0);

        let resolved_rate = div(self.current_stats.failures as f64, self.current_stats.attempts as f64, 1.0, 100.0);
        let intractability = 1.0 / resolved_rate.max(1e-3);

        // We take the weighted average of 1 and the average number of steps per completion,
        // weighted by the probability that this metavariable obtains a rigid equation.
        ((1.0 - prob_non_rigid) + prob_non_rigid*steps_per_completion*intractability).clamp(1.0, 1000.0)
    }
}