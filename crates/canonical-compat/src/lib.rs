use canonical_core::core::*;
use canonical_core::prover::{Prover, Run};
pub mod ir;
pub mod refine;
pub mod reduction;
pub mod ab;
use ir::*;
use std::ops::ControlFlow;
use std::time::SystemTime;
// use crate::refine::{AppState, start_server};

/// Manually construct an IRExpr body.
#[allow(unused_macros)]
macro_rules! t {
    ($s : expr $(, $arg : expr)*) => {
        IRExpr {
            params: vec![],
            lets: vec![],
            spine: IRSpine {
                head: $s.to_string(),
                args: vec![$($arg),*],
                premise_rules: vec![]
            },
            goal_rules: vec![]
        }
    };
}

/// Manually construct a lambda IRExpr.
#[allow(unused_macros)]
macro_rules! l {
    ($params : expr, $s : expr $(, $arg : expr)*) => {
        IRExpr {
            params: $params.iter().map(|name| IRDecl { name: name.to_string(), typ: None, equations: vec![] }).collect(),
            lets: vec![],
            spine: IRSpine {
                head: $s.to_string(),
                args: vec![$($arg),*],
                premise_rules: vec![]
            },
            goal_rules: vec![]
        }
    };
}

/// Manually construct an IRExpr codomain.
#[allow(unused_macros)]
macro_rules! T {
    () => {
        None as Option<IRExpr>
    };
    ($s : expr $(, $arg : expr)*) => {
        Some(t!($s $(, $arg)*))
    };
}

/// Manually construct a Pi IRExpr.
#[allow(unused_macros)]
macro_rules! P {
    ($params : expr, $s : expr $(, $arg : expr)*) => {
        Some(IRExpr {
            params: $params.into_iter().map(|(name, typ)| IRDecl { name: name.to_string(), typ, equations: vec![] }).collect(),
            lets: vec![],
            spine: IRSpine {
                head: $s.to_string(),
                args: vec![$($arg),*],
                premise_rules: vec![]
            },
            goal_rules: vec![]
        })
    };
}


/// Entrypoint for CLI: solve `lean/debug.json`, written by the `+debug` tactic option.
#[tokio::main]
async fn main() {
    // A/B test a change on random examples from `Results/`: gate it on an `AtomicBool`, here `FLAG`.
    // Usage: `canonical-compat [count] [seed]` (defaults: 30 examples, time-based seed).
    // let count = std::env::args().nth(1).and_then(|arg| arg.parse().ok()).unwrap_or(30);
    // let seed = std::env::args().nth(2).and_then(|arg| arg.parse().ok());
    // ab::ab_test(count, seed, |enabled| FLAG.store(enabled, Ordering::Relaxed));

    let problem = IRDecl::load("lean/debug.json".to_string());
    let (decl, tokens) = problem.to_problem();
    canonical_core::ai::start(&tokens);

    // let state = AppState {
    //     current: Prover::new(decl.downgrade(), Run::new(None)),
    //     undo: Vec::new(),
    //     redo: Vec::new(),
    //     autofill: true,
    //     constraints: false,
    //     _owned_decl: decl
    // };

    // start_server(state).await;

    let mut prover = Prover::new(decl.downgrade(), Run::new(None));
    let now = SystemTime::now();
    let solutions = prover.prove(1, true);
    println!("{}", now.elapsed().unwrap().as_secs_f32());
    let root = prover.search_root.clone();
    let _ = prover.restore(&mut vec![root], &mut vec![solutions], &mut |prover| {
        println!("{}", IRExpr::from(&*prover).spine);
        ControlFlow::Break(())
    });
}
