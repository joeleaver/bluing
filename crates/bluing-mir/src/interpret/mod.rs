//! Constant evaluation: an interpreter of MIR, as rustc's
//! `rustc_const_eval::interpret` with its compile-time machine. It
//! evaluates what rustc evaluates when it compiles a library: every free
//! constant and static, and every constant a body uses that does not
//! depend on the body's generic parameters. A value lives in global
//! memory, interned (immutable unless a mutable static's) and checked
//! to be valid for its type.
//!
//! The parts: values and memory (`value`, `memory`), the stack of frames
//! (`frame`), places and operands (`place`, `operand`), what statements,
//! terminators and operators do (`step`, `terminator`, `operator`,
//! `cast`, `discriminant`), and the final value (`intern`, `validity`).

mod cast;
mod counter;
mod discriminant;
mod error;
mod frame;
mod intern;
mod memory;
mod operand;
mod operator;
mod place;
mod step;
mod terminator;
mod util;
mod validity;
mod value;

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use rustc_hash::FxHashMap;

use bluing_base::{Code, Diagnostic, FileId, TextRange};
use bluing_hir::body::BodyOwner;
use bluing_hir::hir::Container;
use bluing_hir::lint::LintLevels;
use bluing_hir::{ConstId, CrateId, StaticId};
use bluing_ty::TyCx;
use bluing_ty::ty::{Substs, Ty};
use bluing_typeck::BodyEnv;

use crate::mir::{Body, ConstantValue, Operand, StatementKind, TerminatorKind};
pub use error::{EvalError, EvalResult};
pub use memory::{Allocation, GlobalAlloc, Globals};
pub use value::{AllocId, Pointer, Provenance, Scalar};

/// The value of a constant: global memory holding a value of `ty`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstValue {
    pub alloc: AllocId,
    pub ty: Ty,
}

/// How far the evaluation of a constant or static got.
#[derive(Clone, Copy, Debug)]
enum State<T> {
    InProgress,
    /// Evaluated; `None` if it failed (and that was reported).
    Done(Option<T>),
}

/// What evaluations share: the program, global memory, the constants
/// and statics evaluated so far, and the problems found.
pub struct Evaluator<'e, 'cx> {
    pub cx: &'e mut TyCx<'cx>,
    bodies: &'e BTreeMap<BodyOwner, Body>,
    lints: &'e LintLevels,
    /// The bodies with errors const checking reported: evaluating them
    /// fails without more errors, as rustc's tainted bodies.
    tainted: &'e BTreeSet<BodyOwner>,
    /// The environment of code without where clauses, where everything
    /// evaluated is.
    env: BodyEnv,
    pub globals: Globals,
    consts: FxHashMap<(ConstId, Substs), State<ConstValue>>,
    statics: FxHashMap<StaticId, State<AllocId>>,
    /// The blocks of each body where the step counter counts.
    counters: FxHashMap<BodyOwner, Rc<Vec<bool>>>,
    /// Types for generic arguments, and layouts, computed so far: the
    /// interpreter asks for the same ones at every step.
    monomorphized: FxHashMap<(Ty, Substs), Ty>,
    layouts: FxHashMap<Ty, Rc<bluing_ty::layout::Layout>>,
    pub diagnostics: Vec<Diagnostic>,
}

impl<'e, 'cx> Evaluator<'e, 'cx> {
    pub fn new(
        cx: &'e mut TyCx<'cx>,
        bodies: &'e BTreeMap<BodyOwner, Body>,
        lints: &'e LintLevels,
        tainted: &'e BTreeSet<BodyOwner>,
    ) -> Self {
        // Evaluated code has no parameters or where clauses; the module
        // only matters to coherence, which evaluation does not ask about.
        let (root, _) = cx
            .hir
            .modules
            .iter()
            .next()
            .expect("a crate has a root module");
        let env = BodyEnv::for_module(cx, root);
        Evaluator {
            cx,
            bodies,
            lints,
            tainted,
            env,
            globals: Globals::default(),
            consts: FxHashMap::default(),
            statics: FxHashMap::default(),
            counters: FxHashMap::default(),
            monomorphized: FxHashMap::default(),
            layouts: FxHashMap::default(),
            diagnostics: Vec::new(),
        }
    }

    /// Evaluates what rustc evaluates in `crates`: free constants,
    /// statics, and the constants their bodies use that do not depend on
    /// generic parameters.
    pub fn evaluate_crates(&mut self, crates: &[CrateId]) {
        let hir = self.cx.hir;
        let in_crates = |module: bluing_hir::ModuleId| crates.contains(&hir.modules[module].krate);
        for (id, c) in hir.consts.iter() {
            if let Container::Module(module) = c.container
                && in_crates(module)
                && self.bodies.contains_key(&BodyOwner::Const(id))
            {
                let substs = self.cx.interner.substs(Vec::new());
                let _ = self.eval_const(id, substs);
            }
        }
        for (id, s) in hir.statics.iter() {
            if in_crates(s.module) && self.bodies.contains_key(&BodyOwner::Static(id)) {
                let _ = self.eval_static(id);
            }
        }
        let bodies = self.bodies;
        for body in bodies.values() {
            for (id, substs) in required_consts(body) {
                if !has_params(self.cx, substs) {
                    let _ = self.eval_const(id, substs);
                }
            }
        }
    }

    /// The value of constant `id` for `substs`, evaluated once; a trait's
    /// constant is the impl's that proves the trait for `substs`.
    pub fn eval_const(&mut self, id: ConstId, substs: Substs) -> EvalResult<ConstValue> {
        let Some((id, substs)) = self.env.resolve_assoc_const(self.cx, id, substs) else {
            let what = "an associated constant no impl gives".to_owned();
            let failure = Failure {
                error: EvalError::NotYetSupported(what),
                at: None,
            };
            self.finish::<()>(BodyOwner::Const(id), Err(failure));
            return Err(EvalError::ErroneousConstant);
        };
        match self.consts.get(&(id, substs)) {
            Some(State::Done(value)) => return value.ok_or(EvalError::ErroneousConstant),
            Some(State::InProgress) => {
                let name = self.cx.hir.consts[id]
                    .name
                    .as_ref()
                    .map_or("_".to_owned(), ToString::to_string);
                return Err(EvalError::Cycle(format!("`{name}`")));
            }
            None => {}
        }
        self.consts.insert((id, substs), State::InProgress);
        let result = frame::Interp::evaluate_const(self, id, substs);
        let value = self.finish(BodyOwner::Const(id), result);
        self.consts.insert((id, substs), State::Done(value));
        value.ok_or(EvalError::ErroneousConstant)
    }

    /// The memory of static `id`, evaluated once.
    pub fn eval_static(&mut self, id: StaticId) -> EvalResult<AllocId> {
        match self.statics.get(&id) {
            Some(State::Done(alloc)) => return alloc.ok_or(EvalError::ErroneousConstant),
            Some(State::InProgress) => {
                let name = self.cx.hir.statics[id].name.to_string();
                return Err(EvalError::Cycle(format!("`{name}`")));
            }
            None => {}
        }
        self.statics.insert(id, State::InProgress);
        let result = frame::Interp::evaluate_static(self, id);
        let alloc = self.finish(BodyOwner::Static(id), result);
        self.statics.insert(id, State::Done(alloc));
        alloc.ok_or(EvalError::ErroneousConstant)
    }

    /// Reports an evaluation's error, where the evaluation was.
    fn finish<T>(&mut self, owner: BodyOwner, result: Result<T, Failure>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(Failure { error, at }) => {
                match error {
                    // Reported where they happened.
                    EvalError::ErroneousConstant | EvalError::StoppedByLint => {}
                    EvalError::Cycle(_) => {
                        let (file, range) = at.unwrap_or_else(|| self.owner_loc(owner));
                        self.diagnostics.push(Diagnostic::new(
                            file,
                            range,
                            Code::Cycle,
                            error.to_string(),
                        ));
                    }
                    error => {
                        let (file, range) = at.unwrap_or_else(|| self.owner_loc(owner));
                        let code = match error {
                            EvalError::NotYetSupported(_) | EvalError::MaybePromoted(_) => {
                                Code::NotYetSupported
                            }
                            _ => Code::ConstEval,
                        };
                        self.diagnostics.push(Diagnostic::new(
                            file,
                            range,
                            code,
                            error.to_string(),
                        ));
                    }
                }
                None
            }
        }
    }

    fn owner_loc(&self, owner: BodyOwner) -> (FileId, TextRange) {
        let hir = self.cx.hir;
        let loc = match owner {
            BodyOwner::Fn(id) => hir.functions[id].loc,
            BodyOwner::Const(id) => hir.consts[id].loc,
            BodyOwner::Static(id) => hir.statics[id].loc,
        };
        (loc.file, loc.range)
    }

    /// The MIR of `owner` (a `what`) to evaluate.
    fn evaluable_body(&self, owner: BodyOwner, what: &str) -> Result<&'e Body, Failure> {
        if self.tainted.contains(&owner) {
            return Err(Failure {
                error: EvalError::ErroneousConstant,
                at: None,
            });
        }
        self.bodies.get(&owner).ok_or_else(|| Failure {
            error: EvalError::NotYetSupported(format!("evaluating a {what} of another crate")),
            at: None,
        })
    }

    fn body(&self, owner: BodyOwner) -> Option<&'e Body> {
        self.bodies.get(&owner)
    }

    fn counters(&mut self, owner: BodyOwner, body: &Body) -> Rc<Vec<bool>> {
        self.counters
            .entry(owner)
            .or_insert_with(|| Rc::new(counter::counter_blocks(body)))
            .clone()
    }
}

/// An evaluation's error, and where in its root frame it happened.
#[derive(Debug)]
pub struct Failure {
    pub error: EvalError,
    pub at: Option<(FileId, TextRange)>,
}

/// The constants `body` uses.
fn required_consts(body: &Body) -> Vec<(ConstId, Substs)> {
    let mut found = Vec::new();
    let mut visit = |operand: &Operand| {
        if let Operand::Constant(constant) = operand
            && let ConstantValue::Unevaluated { id, substs } = constant.value
        {
            found.push((id, substs));
        }
    };
    for block in &body.basic_blocks {
        for statement in &block.statements {
            if let StatementKind::Assign(_, rvalue) = &statement.kind {
                step::rvalue_operands(rvalue, &mut visit);
            }
        }
        if let Some(terminator) = &block.terminator {
            match &terminator.kind {
                TerminatorKind::SwitchInt { discr, .. } => visit(discr),
                TerminatorKind::Call { func, args, .. } => {
                    visit(func);
                    args.iter().for_each(&mut visit);
                }
                TerminatorKind::Assert { cond, .. } => visit(cond),
                _ => {}
            }
        }
    }
    found
}

/// Whether `substs` mention generic parameters.
fn has_params(cx: &TyCx<'_>, substs: Substs) -> bool {
    use bluing_ty::ty::{Const, GenericArg, TyKind};
    cx.interner.args(substs).iter().any(|arg| match *arg {
        GenericArg::Ty(ty) => {
            let mut found = false;
            bluing_typeck::visit_ty(&cx.interner, ty, &mut |kind| {
                if matches!(
                    kind,
                    TyKind::Param(_) | TyKind::Alias(_) | TyKind::Array(_, Const::Param(_))
                ) {
                    found = true;
                }
            });
            found
        }
        GenericArg::Const(Const::Param(_)) => true,
        _ => false,
    })
}
