use crate::ir::*;
use axum::{
    extract::State,
    response::{Html, IntoResponse},
    routing::{get, post},
    Json, Router,
};
use canonical_core::core::*;
use canonical_core::memory::*;
use canonical_core::prover::{Frame, Prover};
use canonical_core::search::*;
use canonical_core::stats::MetaInfo;
use serde::Deserialize;
use serde_json::json;
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};
use std::time::Duration;
use std::thread;
use std::ops::ControlFlow;

/// HTML for the refinement interface.
const HTML: &str = include_str!("../static/index.html");

/// The maximum number of forced moves that can be made on the user's behalf at one time.
const AUTOFILL_LIMIT: u32 = 30;

/// The global state of the backend.
pub static GLOBAL_STATE: OnceLock<Arc<Mutex<AppState>>> = OnceLock::new();

fn lock(state: &Arc<Mutex<AppState>>) -> MutexGuard<'_, AppState> {
    state.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// When there is no server running, start an Axum server with the given AppState.
pub async fn start_server(state: AppState) {
    let state = Arc::new(Mutex::new(state));

    let app = Router::new()
        .route("/", get(index))
        .route("/assign", post(assign))
        .route("/undo", post(undo))
        .route("/redo", post(redo))
        .route("/reset", post(reset))
        .route("/term", post(term))
        .route("/canonical", post(canonical))
        .route("/canonical1", post(canonical1))
        .route("/set", post(set))
        .with_state(state.clone());

    let _ = GLOBAL_STATE.set(state);

    let listener = tokio::net::TcpListener::bind("0.0.0.0:3000").await.unwrap();
    axum::serve(listener, app).await.unwrap();
}

/// An assignment taken back from a frame: the arguments of `Meta::assign`, and the children.
pub type Undone = (W<Frame>, Assignment, Vec<Box<dyn Constraint>>, Vec<S<Frame>>);

/// Internal state for the Axum webserver.
pub struct AppState {
    /// The prover for the term currently being displayed.
    pub current: Prover,
    /// The undo stack: the frames each action assigned, parents first.
    pub undo: Vec<Vec<W<Frame>>>,
    /// The redo stack: the assignments of each undone action, children first.
    pub redo: Vec<Vec<Undone>>,
    /// Whether to automatically make forced moves. 
    pub autofill: bool,
    pub constraints: bool,

    // For ownership purposes.
    pub _owned_decl: S<Decl>
}

unsafe impl Send for AppState {}

/// Sent from JS to represent an assignment.
#[derive(Deserialize, Debug)]
struct Assign {
    /// Hashcode of the metavariable to assign.
    meta_id: usize,
    // DeBruijnIndex
    debruijn: u32,
    index: usize,
    def: bool
}

/// Data structure sent when Solve1 is pressed.
#[derive(Deserialize)]
struct Solve1 {
    /// Hashcode of the metavariable to be solved.
    meta_id: usize
}

/// Retrieve the HTML file.
async fn index() -> impl IntoResponse {
    Html(HTML)
}

/// Get the current term as HTML, the next metavariable, and the metavariables of each component.
async fn term(State(state): State<Arc<Mutex<AppState>>>) -> Json<serde_json::Value> {
    let state = lock(&state);
    let meta = state.current.meta.downgrade();
    let mut owned_linked = Vec::new();
    let term = IRSpine::from_body::<false>(Term { base: meta.clone(), es: meta.borrow().gamma.clone() }.whnf::<false, ()>(&mut owned_linked, &mut (), false), true);

    let id = |meta: &W<Meta>| (meta.borrow() as *const Meta as usize).to_string();
    let leaves = &state.current.leaves;
    let next = leaves.first().map(|f| id(&f.borrow().component.next.meta));
    let components: Vec<Vec<String>> = leaves.iter().map(|f| f.borrow().component.unassigned.iter().map(id).collect()).collect();

    return Json(json!({
        "html": term.to_string(),
        "next": next,
        "components": components,
        "undo": !state.undo.is_empty(),
        "redo": !state.redo.is_empty(),
        "autofill": state.autofill,
        "constraints": state.constraints
    }));
}

/// Perform the assignment on the prover in the state. 
async fn assign(
    State(state): State<Arc<Mutex<AppState>>>,
    Json(assign): Json<Assign>,
) -> Json<serde_json::Value> {
    let mut state = lock(&state);

    let index = if assign.def {
        Index::Let(assign.index)
    } else {
        Index::Param(assign.index)
    };
    let mut db = DeBruijnIndex(DeBruijn(assign.debruijn), index);
    let mut meta = find_with_id(&state.current, assign.meta_id).unwrap();

    let mut frames = Vec::new();
    for _ in 0..AUTOFILL_LIMIT {
        let Some(frame) = refine(&mut state.current, meta, db) else { break };
        frames.push(frame);
        if !state.autofill { break }
        let Some(found) = find_autofill(state.current.meta.downgrade()) else { break };
        (meta, db) = found;
    }
    record(&mut state, frames);
    Json(json!({}))
}

/// Record an action that assigned `frames`, parents first.
fn record(state: &mut AppState, frames: Vec<W<Frame>>) {
    if frames.is_empty() { return }
    state.redo.clear();
    state.undo.push(frames);
}

/// The leaf of `prover` whose component holds `meta`.
fn leaf(prover: &Prover, meta: &W<Meta>) -> Option<usize> {
    prover.leaves.iter().position(|f| f.borrow().component.unassigned.contains(meta))
}

/// Apply a user choice: assign `head` to `meta` in the leaf that holds it, returning that frame.
/// If the choice is refused, nothing changes.
fn refine(prover: &mut Prover, meta: W<Meta>, head: DeBruijnIndex) -> Option<W<Frame>> {
    let i = leaf(prover, &meta)?;
    let mut frame = prover.leaves[i].clone();
    let linked = meta.borrow().gamma.sub_es(head.0).linked.unwrap();
    let (assn, constraints, info) = test(head, linked, meta.clone())??;
    frame.borrow_mut().component.next = MetaInfo::new(meta);
    frame.borrow_mut().initialize(1e4, 0.0);
    let mut children = prover.assign(frame.clone(), assn, constraints, &info);
    prover.leaves.swap_remove(i);
    for child in children.iter_mut() {
        child.borrow_mut().compute_domain();
        prover.leaves.push(child.downgrade());
    }
    if children.is_empty() { prover.completed.push(frame.clone()) }
    frame.borrow_mut().children = Some(children);
    Some(frame)
}

/// Undo an action: take back its assignments, children first.
async fn undo(State(state): State<Arc<Mutex<AppState>>>) -> Json<serde_json::Value> {
    let mut state = lock(&state);
    let AppState { current, undo, redo, .. } = &mut *state;
    if let Some(frames) = undo.pop() {
        redo.push(frames.into_iter().rev().map(|mut frame| {
            let children = frame.borrow_mut().children.take().unwrap();
            current.leaves.retain(|leaf| !children.iter().any(|child| leaf.points_to(child)));
            current.leaves.push(frame.clone());
            current.completed.retain(|f| *f != frame);
            let (assignment, constraints) = frame.borrow_mut().component.next.meta.borrow_mut().unassign();
            (frame, assignment, constraints, children)
        }).collect());
    }
    Json(json!({}))
}

/// Redo an action: put back its assignments, parents first.
async fn redo(State(state): State<Arc<Mutex<AppState>>>) -> Json<serde_json::Value> {
    let mut state = lock(&state);
    let AppState { current, undo, redo, .. } = &mut *state;
    if let Some(undone) = redo.pop() {
        undo.push(undone.into_iter().rev().map(|(mut frame, assignment, constraints, children)| {
            frame.borrow_mut().component.next.meta.borrow_mut().assign(assignment, constraints);
            current.leaves.retain(|leaf| *leaf != frame);
            current.leaves.extend(children.iter().map(S::downgrade));
            if children.is_empty() { current.completed.push(frame.clone()) }
            frame.borrow_mut().children = Some(children);
            frame
        }).collect());
    }
    Json(json!({}))
}

/// Reset the prover to a single metavariable.
async fn reset(State(state): State<Arc<Mutex<AppState>>>) -> Json<serde_json::Value> {
    let mut state = lock(&state);
    state.undo = Vec::new();
    state.redo = Vec::new();
    state.current = Prover::new(state._owned_decl.downgrade(), state.current.run.clone());
    Json(json!({}))
}

/// Attempt to complete the proof with Canonical.
async fn canonical(State(state): State<Arc<Mutex<AppState>>>) -> Json<serde_json::Value> {
    let mut state = lock(&state);
    let mut frames = Vec::new();
    while !state.current.leaves.is_empty() && solve(&mut state.current, 0, &mut frames) {}
    record(&mut state, frames);
    Json(json!({}))
}

/// Attempt to complete the component of the selected metavariable with Canonical.
async fn canonical1(State(state): State<Arc<Mutex<AppState>>>, Json(solve1) : Json<Solve1>) -> Json<serde_json::Value> {
    let mut state = lock(&state);
    let meta = find_with_id(&state.current, solve1.meta_id).unwrap();
    let i = leaf(&state.current, &meta).unwrap();
    let mut frames = Vec::new();
    solve(&mut state.current, i, &mut frames);
    record(&mut state, frames);
    Json(json!({}))
}

/// List the frames under the solved `frame`, parents first.
fn assigned(frame: W<Frame>, frames: &mut Vec<W<Frame>>) {
    frames.push(frame.clone());
    for child in frame.borrow().children.as_ref().unwrap() { assigned(child.downgrade(), frames) }
}

/// Run Canonical for up to one second under leaf `i` of `prover`, listing the frames of a solution in `frames`.
fn solve(prover: &mut Prover, i: usize, frames: &mut Vec<W<Frame>>) -> bool {
    let run = Run::new(None);
    prover.run = run.clone();
    thread::spawn(move || {
        thread::sleep(Duration::from_secs(1));
        run.flag.store(false, Ordering::Relaxed);
    });
    let root = prover.search_root.clone();
    let mut leaves = prover.leaves.clone();
    prover.search_root = leaves[i].clone();
    let solutions = prover.prove(1, false);
    // Put the first term in place.
    let solved = prover.restore(&mut vec![leaves[i].clone()], &mut vec![solutions], &mut |_| ControlFlow::Break(())).is_break();
    if solved { assigned(leaves.swap_remove(i), frames) }
    prover.search_root = root;
    prover.leaves = leaves;
    solved
}

/// Find the unassigned metavariable with the given id.
fn find_with_id(prover: &Prover, id: usize) -> Option<W<Meta>> {
    prover.leaves.iter().flat_map(|f| f.borrow().component.unassigned.iter())
        .find(|meta| meta.borrow() as *const Meta as usize == id).cloned()
}

/// If there exists a metavariable with a single domain element, 
/// return that metavariable and the `DeBruijnIndex` of the variable.
fn find_autofill(meta: W<Meta>) -> Option<(W<Meta>, DeBruijnIndex)> {
    match &meta.borrow().assignment {
        None => {
            let domain: Vec<(DeBruijnIndex, W<Linked>)> = meta.borrow().gamma.iter()
            .filter(|(db, linked)| {
                test(db.clone(), linked.clone(), meta.clone()).is_some_and(|o| o.is_some())
            }).collect();

            if domain.len() == 1 {
                Some((meta, domain[0].0))
            } else {
                None
            }
        }
        Some(assignment) => {
            for arg in assignment.args.iter() {
                if let Some(found) = find_autofill(arg.downgrade()) {
                    return Some(found);
                }
            }
            None
        }
    }
}

/// A key-value pair, for setting options through Axum.
#[derive(Deserialize)]
struct KV {
    key: String,
    value: bool
}

/// Sets the given option flag.
async fn set(State(state): State<Arc<Mutex<AppState>>>, Json(kv) : Json<KV>) -> Json<serde_json::Value> {
    let mut state = lock(&state);

    if kv.key == "autofill" {
        state.autofill = kv.value;
    } else if kv.key == "constraints" {
        state.constraints = kv.value;
    }
    Json(json!({}))
}

