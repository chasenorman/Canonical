// https://github.com/leanprover/lean4/blob/master/src/include/lean/lean.h
use std::ffi::{CStr, CString, c_char, c_void};
use canonical_compat::ir::*;
use canonical_core::ai::{self, Symbols};
use canonical_core::prover::*;
use std::collections::HashMap;
use std::path::Path;
use std::thread;
use std::time::Duration;
use std::sync::atomic::Ordering;
use std::sync::mpsc;
use std::ops::ControlFlow;
use std::sync::{Mutex, Arc, Condvar};
use std::sync::TryLockError;
use once_cell::sync::Lazy;
use canonical_compat::refine::*;
use tokio::runtime::Runtime;
use std::panic;
use std::sync::MutexGuard;
use std::time::SystemTime;
// use std::fs::OpenOptions;
// use std::io::Write;

#[repr(C)]
pub struct LeanObject {
    m_rc: i32,
    m_cs_sz: u16,
    m_other: u8,
    m_tag: u8,
}

fn lean_is_scalar(o: *const LeanObject) -> bool {
    (o as usize) & 1 == 1
}

fn lean_box(n: usize) -> *const LeanObject {
    ((n << 1) | 1) as *const LeanObject
}

fn lean_unbox(o: *const LeanObject) -> usize {
    (o as usize) >> 1
}

// fn lean_obj_tag(o: *const LeanObject) -> usize {
//     if lean_is_scalar(o) {
//         lean_unbox(o)
//     } else {
//         unsafe { (*o).m_tag as usize }
//     }
// }

#[repr(C)]
pub struct LeanStringObject {
    m_header: LeanObject,
    m_size: usize,
    m_capacity: usize,
    m_length: usize,
    // m_data: [c_char; 0],
}

fn to_string(s: *const LeanStringObject) -> String {
    unsafe {
        assert!((*s).m_header.m_tag == 249);
        let ptr = (s as *const c_char).add(std::mem::size_of::<LeanStringObject>());
        CStr::from_ptr(ptr).to_string_lossy().into_owned()
    }
}

fn to_lean_string(s: &str) -> *const LeanStringObject {
    let c_str = CString::new(s).unwrap().into_raw();
    unsafe { lean_mk_string(c_str as *const i8) }
}

#[repr(C)]
pub struct LeanArrayObject {
    m_header: LeanObject,
    m_size: usize,
    m_capacity: usize,
    // m_data: [*const LeanObject; 0]
}

fn to_vec(arr: *const LeanArrayObject) -> Vec<*const LeanObject> {
    unsafe {
        assert!((*arr).m_header.m_tag == 246);
        let ptr = (arr as *const u8).add(std::mem::size_of::<LeanArrayObject>()) as *const *const LeanObject;
        (0..(*arr).m_size).map(|i| *ptr.add(i)).collect()
    }
}

fn to_lean_array(v: &Vec<*const LeanObject>) -> *const LeanArrayObject {
    unsafe {
        let capacity = v.len();
        let sz = std::mem::size_of::<LeanArrayObject>() + std::mem::size_of::<*const LeanObject>() * capacity;
        let o = lean_alloc_object(sz) as *mut LeanArrayObject;
        (*o).m_header = LeanObject { m_rc: 1, m_cs_sz: 0, m_other: 0, m_tag: 246 };
        (*o).m_size = capacity;
        (*o).m_capacity = capacity;
        let ptr = (o as *const u8).add(std::mem::size_of::<LeanArrayObject>()) as *mut *const LeanObject;
        for (i, x) in v.iter().enumerate() {
            ptr.add(i).write(*x);
        }
        o
    }
}

#[repr(C)]
pub struct LeanCtorObject {
    m_header: LeanObject
    // m_objs: [*const LeanObject; 0]
}

fn lean_align(v: usize, a: usize) -> usize {
    (v / a) * a + a * (if v % a != 0 { 1 } else { 0 }) 
}

// fn lean_get_slot_idx(sz: usize) -> usize {
//     assert!(sz > 0);
//     assert!(lean_align(sz, 8) == sz);
//     sz / 8 - 1
// }

fn lean_alloc_small_object(sz: usize) -> *mut LeanObject {
    let sz = lean_align(sz, 8);
    unsafe {
        let mem = mi_malloc_small(sz);
        if mem.is_null() {
            lean_internal_panic_out_of_memory();
        }
        let o = mem as *mut LeanObject;
        (*o).m_cs_sz = sz as u16;
        return o;
    }
}

fn lean_alloc_ctor_memory(sz: usize) -> *mut LeanCtorObject {
    let sz1 = lean_align(sz, 8);
    let r = lean_alloc_small_object(sz);
    unsafe {
        if sz1 > sz {
            let end = (r as *const u8).add(sz1) as *mut usize;
            end.sub(1).write(0);
        }
    }
    return r as *mut LeanCtorObject;
}

#[repr(C)]
pub struct LeanOption {
    m_header: LeanObject,
    val: *const LeanObject
}

fn to_option(o: *const LeanOption) -> Option<*const LeanObject> {
    unsafe {
        if lean_is_scalar(o as *const LeanObject) {
            assert!(lean_unbox(o as *const LeanObject) == 0);
            None
        } else {
            Some((*o).val)
        }
    }
}

fn to_lean_option(opt: &Option<*const LeanObject>) -> *const LeanOption {
    unsafe {
        match opt {
            None => lean_box(0) as *const LeanOption,
            Some(x) => {
                let o = lean_alloc_ctor(1, 1, 0) as *mut LeanOption;
                (*o).val = *x;
                o
            }
        }
    }
}

fn lean_alloc_ctor(tag: usize, num_objs: usize, scalar_sz: usize) -> *mut LeanCtorObject {
    assert!(tag <= 244);
    assert!(num_objs < 256);
    assert!(scalar_sz < 1024);
    let sz = std::mem::size_of::<LeanCtorObject>() + std::mem::size_of::<*const LeanObject>() * num_objs + scalar_sz;
    let o = lean_alloc_ctor_memory(sz);
    unsafe {
        (*o).m_header = LeanObject { m_rc: 1, m_cs_sz: 0, m_other: num_objs as u8, m_tag: tag as u8 };
    }
    o
}

#[repr(C)]
pub struct LeanRule {
    m_header: LeanObject,
    lhs: *const LeanSpine,
    rhs: *const LeanSpine,
    attribution: *const LeanArrayObject,
    is_redex: bool,
    speculative: bool
}

fn to_ir_rule(r: *const LeanRule) -> IREquation {
    unsafe {
        IREquation {
            lhs: to_ir_spine((*r).lhs),
            rhs: to_ir_spine((*r).rhs),
            attribution: to_vec((*r).attribution).iter().map(|x| to_string(*x as *const LeanStringObject)).collect(),
            is_redex: (*r).is_redex,
            speculative: (*r).speculative
        }
    }
}

fn to_lean_rule(r: &IREquation) -> *const LeanRule {
    unsafe {
        let o = lean_alloc_ctor(0, 3, 1) as *mut LeanRule;
        (*o).lhs = to_lean_spine(&r.lhs);
        (*o).rhs = to_lean_spine(&r.rhs);
        (*o).attribution = to_lean_array(&r.attribution.iter().map(|x| to_lean_string(x) as *const LeanObject).collect());
        (*o).is_redex = r.is_redex;
        o
    }
}


#[repr(C)]
pub struct LeanDecl {
    m_header: LeanObject,
    name: *const LeanStringObject,
    typ: *const LeanOption, // Option LeanExpr
    rules: *const LeanArrayObject
}

fn to_ir_decl(l: *const LeanDecl) -> IRDecl {
    unsafe {
        IRDecl {
            name: to_string((*l).name),
            typ: to_option((*l).typ).map(|t| to_ir_expr(t as *const LeanExpr)),
            equations: to_vec((*l).rules).iter().map(|x| to_ir_rule(*x as *const LeanRule)).collect()
        }
    }
}

fn to_lean_decl(d: &IRDecl) -> *const LeanDecl {
    unsafe {
        let o = lean_alloc_ctor(0, 3, 0) as *mut LeanDecl;
        (*o).name = to_lean_string(&d.name);
        (*o).typ = to_lean_option(&d.typ.as_ref().map(|t| to_lean_expr(t) as *const LeanObject));
        (*o).rules = to_lean_array(&d.equations.iter().map(|x| to_lean_rule(x) as *const LeanObject).collect());
        o
    }
}

#[repr(C)]
pub struct LeanSpine {
    m_header: LeanObject,
    head: *const LeanStringObject,
    args: *const LeanArrayObject,

    premise_rules: *const LeanArrayObject
}

fn to_ir_spine(s: *const LeanSpine) -> IRSpine {
    unsafe {
        IRSpine {
            head: to_string((*s).head),
            args: to_vec((*s).args).iter().map(|x| to_ir_expr(*x as *const LeanExpr)).collect(),
            premise_rules: Vec::new()
        }
    }
}

fn to_lean_spine(s: &IRSpine) -> *const LeanSpine {
    unsafe {
        let o = lean_alloc_ctor(0, 3, 0) as *mut LeanSpine;
        (*o).head = to_lean_string(&s.head);
        (*o).args = to_lean_array(&s.args.iter().map(|x| to_lean_expr(x) as *const LeanObject).collect());
        (*o).premise_rules = to_lean_array(&s.premise_rules.iter().map(|x| to_lean_string(x) as *const LeanObject).collect());
        o
    }
}

#[repr(C)]
pub struct LeanExpr {
    m_header: LeanObject,
    params: *const LeanArrayObject,
    lets: *const LeanArrayObject,
    spine: *const LeanSpine,

    goal_rules: *const LeanArrayObject
}

fn to_ir_expr(expr: *const LeanExpr) -> IRExpr {
    unsafe {
        IRExpr {
            params: to_vec((*expr).params).iter().map(|x| to_ir_decl(*x as *const LeanDecl)).collect(),
            lets: to_vec((*expr).lets).iter().map(|x| to_ir_decl(*x as *const LeanDecl)).collect(),
            spine: to_ir_spine((*expr).spine),

            goal_rules: Vec::new()
        }
    }
}

fn to_lean_expr(expr: &IRExpr) -> *const LeanExpr {
    unsafe {
        let o = lean_alloc_ctor(0, 4, 0) as *mut LeanExpr;
        (*o).params = to_lean_array(&expr.params.iter().map(|x| to_lean_decl(x) as *const LeanObject).collect());
        (*o).lets = to_lean_array(&expr.lets.iter().map(|x| to_lean_decl(x) as *const LeanObject).collect());
        (*o).spine = to_lean_spine(&expr.spine);

        (*o).goal_rules = to_lean_array(&expr.goal_rules.iter().map(|x| to_lean_string(x) as *const LeanObject).collect());
        o
    }
}

#[repr(C)]
pub struct CanonicalResult {
    m_header: LeanObject,
    terms: *const LeanArrayObject,
    steps: u32,
    time: f32
}

fn to_canonical_result(terms: *const LeanArrayObject, steps: u32, time: f32) -> *const CanonicalResult {
    unsafe {
        let scalar_sz = std::mem::size_of::<u32>()*4 + std::mem::size_of::<f32>();
        let o = lean_alloc_ctor(0, 1, scalar_sz) as *mut CanonicalResult;
        (*o).terms = terms;
        (*o).steps = steps;
        (*o).time = time;
        o
    }
}

// static inline lean_obj_res lean_io_result_mk_ok(lean_obj_arg a) {
//     lean_object * r = lean_alloc_ctor(0, 2, 0);
//     lean_ctor_set(r, 0, a);
//     lean_ctor_set(r, 1, lean_box(0));
//     return r;
// }

#[repr(C)]
pub struct LeanResult {
    m_header: LeanObject,
    first: *const LeanObject,
    second: *const LeanObject
}


unsafe fn lean_io_result_mk_ok(a: *const LeanObject) -> *const LeanResult {
    let r = lean_alloc_ctor(0, 2, 0) as *mut LeanResult;
    (*r).first = a;
    (*r).second = lean_box(0);
    return r;
}

unsafe fn lean_io_result_mk_error(e: *const LeanObject) -> *const LeanResult {
    let r = lean_alloc_ctor(1, 2, 0) as *mut LeanResult;
    (*r).first = e;
    (*r).second = lean_box(0);
    return r;
}

extern "C" {
    fn lean_mk_string(s: *const i8) -> *const LeanStringObject;
    fn lean_alloc_object(sz: usize) -> *const LeanObject;
    // fn lean_alloc_small(sz: usize, slot_idx: usize) -> *const LeanObject;
    // fn lean_io_check_canceled_core() -> bool;
    fn mi_malloc_small(sz: usize) -> *mut c_void;
    fn lean_internal_panic_out_of_memory();
    fn lean_mk_io_user_error(str: *const LeanStringObject) -> *const LeanObject;
    // fn lean_dbg_trace(s: *const LeanStringObject, f: *const LeanObject);
}

#[no_mangle]
pub extern "C" fn spine_to_string(spine: *const LeanSpine) -> *const LeanStringObject {
    to_lean_string(&to_ir_spine(spine).to_string())
}

/// `termToString` in Lean.
#[no_mangle]
pub extern "C" fn term_to_string(term: *const LeanExpr) -> *const LeanStringObject {
    to_lean_string(&to_ir_expr(term).to_string())
}

/// `typToString` in Lean.
#[no_mangle]
pub extern "C" fn typ_to_string(typ: *const LeanExpr) -> *const LeanStringObject {
    to_lean_string(&AsType(&to_ir_expr(typ)).to_string())
}

/// `ruleToString in Lean`.
#[no_mangle]
pub extern "C" fn rule_to_string(rule: *const LeanRule) -> *const LeanStringObject {
    to_lean_string(format!("{:?}", &to_ir_rule(rule)).as_str())
}

pub struct Lock {
    locked: Mutex<bool>,
    cvar: Condvar,
}

impl Lock {
    pub fn new() -> Self {
        Self {
            locked: Mutex::new(false),
            cvar: Condvar::new(),
        }
    }

    pub fn lock(&self) {
        let mut guard = self.locked.lock().unwrap();
        while *guard {
            guard = self.cvar.wait(guard).unwrap();
        }
        *guard = true;
    }

    pub fn unlock(&self) {
        let mut guard = self.locked.lock().unwrap();
        *guard = false;
        self.cvar.notify_one();
    }
}

#[repr(C)]
pub struct LeanSave {
    m_header: LeanObject,
    file: *const LeanStringObject,
    metadata: *const LeanStringObject,
    steps: u32
}

#[repr(C)]
pub struct LeanSettings {
    m_header: LeanObject,
    save: *const LeanOption, // Option LeanSave
    count: usize,
    timeout: u64,
    ai: bool
}

/// This lock ensures that we only have one instance running at a time.
static INSTANCE: Lazy<Mutex<()>> = Lazy::new(|| Mutex::new(()));

/// Clear `RUN.flag` to cancel the ongoing problem.
static RUN: Lazy<Arc<Run>> = Lazy::new(|| Run::new(None));

unsafe fn to_lean_result<F, G>(instance: Option<MutexGuard<'_, ()>>, f: F, g: G) -> *const LeanResult
where
    F: FnOnce() -> *const LeanObject + panic::UnwindSafe,
    G: FnOnce() -> ()
{
    std::panic::set_hook(Box::new(|_| {}));
    match panic::catch_unwind(f) {
        Ok(ptr) => {
            drop(instance);
            lean_io_result_mk_ok(ptr)
        }
        Err(e) => {
            drop(instance);
            g();
            let msg = if let Some(s) = e.downcast_ref::<String>() { s.as_str() } else 
                            if let Some(s) = e.downcast_ref::<&'static str>() { *s } else 
                            { "internal panic" };
            lean_io_result_mk_error(lean_mk_io_user_error(to_lean_string(msg)))
        }
    }
}

/// `canonical` in Lean.
#[no_mangle]
pub unsafe extern "C" fn canonical(decl: *const LeanDecl, settings: *const LeanSettings) -> *const LeanResult {
    let instance = INSTANCE.lock().unwrap();
    to_lean_result(Some(instance), || {
        let ir_decl = to_ir_decl(decl);
        let (tx, rx) = mpsc::channel();
        let count = (*settings).count;

        let (problem, tokens) = ir_decl.to_problem();
        if (*settings).ai { canonical_core::ai::start(&tokens); }
        let mut prover = Prover::new(problem.downgrade(), RUN.clone());
        let mut histogram = tokens.histogram();

        let start = SystemTime::now();

        let worker = thread::spawn(move || {
            let solutions = prover.prove(count, false);
            tx.send(()).unwrap();
            let mut found = Vec::new();
            let root = prover.search_root.clone();
            let _ = prover.restore(&mut vec![root], &mut vec![solutions], &mut |prover| {
                if found.is_empty() { ai::count(&prover.meta.downgrade(), &mut histogram); }
                found.push(IRExpr::from(&*prover));
                if found.len() < count { ControlFlow::Continue(()) } else { ControlFlow::Break(()) }
            });
            prover.backtrack(prover.search_root.clone());
            (found, histogram, prover.search_root.borrow().steps)
        });

        let _ = rx.recv_timeout(Duration::from_secs((*settings).timeout));
        RUN.flag.store(false, Ordering::Relaxed);
        match worker.join() {
            Ok((v, histogram, steps)) => {
                let time = SystemTime::now().duration_since(start).unwrap().as_secs_f32();
                if let Some(save) = to_option((*settings).save).map(|save| save as *const LeanSave) {
                    if steps >= (*save).steps && !v.is_empty() {
                        let metadata = HashMap::from([("metadata".to_string(), to_string((*save).metadata)),
                            ("steps".to_string(), steps.to_string()), ("time".to_string(), time.to_string())]);
                        Symbols::new(&tokens).save(&histogram, metadata, Path::new(&to_string((*save).file)));
                    }
                }
                let terms = to_lean_array(&v.iter().map(|x| to_lean_expr(x) as *const LeanObject).collect());
                to_canonical_result(terms, steps, time) as *const LeanObject
            }
            Err(e) => {
                let msg = if let Some(s) = e.downcast_ref::<String>() { s.as_str() } else 
                                if let Some(s) = e.downcast_ref::<&'static str>() { *s } else 
                                { "internal panic" };
                panic!("{}", msg);
            }
        }
    }, || {
        RUN.flag.store(false, Ordering::Relaxed);
    })
}

/// `cancel` in Lean.
#[no_mangle]
pub unsafe extern "C" fn cancel() -> *const LeanResult {
    while matches!(INSTANCE.try_lock(), Err(TryLockError::WouldBlock)) {
        RUN.flag.store(false, std::sync::atomic::Ordering::Relaxed);
        std::thread::yield_now();
    }
    lean_io_result_mk_ok(lean_box(0))
}

/// `refine` in Lean.
#[no_mangle]
pub unsafe extern "C" fn refine(decl: *const LeanDecl) -> *const LeanResult {
    to_lean_result(None, || {
        let ir_decl = to_ir_decl(decl);
        let (problem, _) = ir_decl.to_problem();
        let current = Prover::new(problem.downgrade(), RUN.clone());

        let new_state = AppState {
            current,
            undo: Vec::new(),
            redo: Vec::new(),
            autofill: true,
            constraints: false,
            _owned_decl: problem
        };

        match GLOBAL_STATE.get() {
            None => {
                thread::spawn(move || { 
                    Runtime::new().unwrap().block_on(async {
                        start_server(new_state).await;
                    });
                });
            }
            Some(state) => {
                *state.lock().unwrap_or_else(|e| e.into_inner()) = new_state;
            }
        }
        lean_box(0)
    }, || {})
}

/// `getRefinement` in Lean.
#[no_mangle]
pub unsafe extern "C" fn get_refinement() -> *const LeanResult {
    to_lean_result(None, || {
        match GLOBAL_STATE.get() {
            None => panic!("No refine server running!"),
            Some(state) => {
                let state = state.lock().unwrap_or_else(|e| e.into_inner());
                to_lean_expr(&IRExpr::from(&state.current)) as *const LeanObject
            }
        }
    }, || {})
}

/// `saveProblem` in Lean.
#[no_mangle]
pub unsafe extern "C" fn save_problem(decl: *const LeanDecl, file: *const LeanStringObject) -> *const LeanResult {
    let ir_decl = to_ir_decl(decl);
    ir_decl.save(to_string(file));
    lean_io_result_mk_ok(lean_box(0))
}

// fn print_force(s: String) -> Result<(), std::io::Error> {
//     let mut file = OpenOptions::new()
//         .append(true)
//         .create(true)
//         .open("output.txt")?;

//     file.write(s.as_bytes())?;
//     file.write(b"\n")?;
//     file.flush()?;
//     Ok(())
// }
