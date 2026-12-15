use crate::core::*;
use crate::memory::{S, W, WVec};
use crate::stats::*;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};

/// A flag and the chain of flags enclosing it: a search runs while all of them are set.
/// Clear `flag` to cancel the searches under it.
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

/// Generic flag for A/B testing: gate the experimental behavior on this, and the
/// harness in canonical-compat will run with it off (A) and on (B).
pub static EXPERIMENT: AtomicBool = AtomicBool::new(false);

/// Construct and test the `Assignment` from refining `meta` with `head`.
pub fn test(head: DeBruijnIndex, curr: W<Linked>, mut meta: W<Meta>) -> Option<Option<(Assignment, Vec<Box<dyn Constraint>>, AssignmentInfo)>> {
    let Some(context) = curr.borrow().node.entry.context.as_ref() else { return None };
    let Some(tb) = context.0.borrow().typ.as_ref().unwrap().borrow().bindings.borrow()[head.1].borrow().typ.as_ref() else { return None };
    let args: Vec<S<Meta>> = tb.borrow().args_metas(Some(meta.clone()));
    let gamma = meta.borrow().gamma.clone();
    let mut _owned_linked = Vec::new();
    let var_type = context.get(head.1, Entry::subst(Subst(WVec::new(&args), gamma.clone())), &mut _owned_linked);

    meta.borrow_mut().assignment = Some(Assignment {
        head, args, decl: var_type.0.clone(), changes: Vec::new(), _owned_linked,
        var_type: Some(var_type.clone()),
        typing_involved: Vec::new(),
        equations_involved: Vec::new()
    });

    let Some(constraints) = meta.clone().borrow_mut().test_assignment(meta.clone()) else {
        // Constraint violation.
        meta.borrow_mut().assignment = None;
        return Some(None);
    };
    
    let assignment_info = AssignmentInfo::new(meta.clone());
    let mut assignment = meta.borrow_mut().assignment.take().unwrap();

    // Calculate the `typ` and `gamma` of the new metavariables.
    for i in 0..tb.borrow().bindings.borrow().params.len() {
        let arg = assignment.args[i].borrow_mut(); 
        let var_id = next_u64();
        let let_id = next_u64();
        let typ = var_type.get(Index::Param(i), 
            Entry { params_id: var_id, lets_id: let_id, subst: None, context: None }, &mut assignment._owned_linked
        );
        arg.constraints = typ.0.borrow().constraints.iter().map(|(p, g, allow_redexes, indices)| {
            let result: Box<dyn Constraint> = Box::new(Equation { premise: Term { base: p.downgrade(), es: var_type.1.clone() }, goal: Term { base: g.downgrade(), es: var_type.1.clone() }, allow_redexes: *allow_redexes, parent: meta.clone(), index: Some(assignment.equations_involved.len()) });
            assignment.equations_involved.push(var_type.1.get_many(indices));
            result
        }).collect();
        arg.gamma = gamma.append(Node {
            entry: Entry { params_id: var_id, lets_id: let_id, subst: None, context: Some(typ.clone()) },
            bindings: arg.bindings.clone()
        }, &mut assignment._owned_linked);

        arg.gamma_involved.extend(arg.gamma.involved());
        arg.typ_involved.extend(typ.1.get_many(&typ.0.borrow().codomain_mvars));

        arg.typ = Some(typ);
    }
    Some(Some((assignment, constraints, assignment_info)))
}