//! Constant evaluation: an interpreter of MIR, as rustc's
//! `rustc_const_eval::interpret` with its compile-time machine. It
//! evaluates what rustc evaluates when it compiles a library: every free
//! constant and static, and every constant a body requires that does not
//! depend on the body's generic parameters (also those promoted out of
//! it). A value lives in global
//! memory, interned (immutable unless a mutable static's) and checked
//! to be valid for its type.
//!
//! The parts: the MIR run, promoted when first needed (`bodies`), values
//! and memory (`value`, `memory`), the stack of frames (`frame`), places and operands (`place`, `operand`), what statements,
//! terminators and operators do (`step`, `terminator`, `operator`,
//! `cast`, `discriminant`), and the final value (`intern`, `validity`).

mod bodies;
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

use std::collections::BTreeMap;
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

use crate::check_consts::QualifCx;
use crate::mir::{Body, ConstantValue, Promoted};
pub use bodies::MirUnavailable;
pub use error::{EvalError, EvalResult};
pub(crate) use frame::Interp;
pub use memory::{Allocation, GlobalAlloc, Globals};
pub(crate) use operand::Op;
pub(crate) use operator::int_text;
pub use util::mask as size_mask;
pub(crate) use value::Immediate;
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

/// What evaluations share: the program's MIR (each body promoted when
/// first needed), global memory, the constants and statics evaluated so
/// far, and the problems found.
pub struct Evaluator<'e, 'cx> {
    pub cx: &'e mut TyCx<'cx>,
    /// Every body's MIR, built and simplified, before promotion.
    built: &'e BTreeMap<BodyOwner, Body>,
    /// Each body after promotion (rustc's `mir_promoted`).
    mir: FxHashMap<BodyOwner, bodies::Promotion>,
    /// Const checking of constant contexts, which promotion asks about.
    pub(crate) qualifs: QualifCx<'e>,
    lints: &'e LintLevels,
    /// The environment of code without where clauses, where everything
    /// evaluated is.
    env: BodyEnv,
    pub globals: Globals,
    consts: FxHashMap<(ConstId, Substs), State<ConstValue>>,
    statics: FxHashMap<StaticId, State<AllocId>>,
    promoteds: FxHashMap<(BodyOwner, Promoted, Substs), State<ConstValue>>,
    /// The blocks of each body where the step counter counts.
    counters: FxHashMap<(BodyOwner, Option<Promoted>), Rc<Vec<bool>>>,
    /// Types for generic arguments, and layouts, computed so far: the
    /// interpreter asks for the same ones at every step.
    monomorphized: FxHashMap<(Ty, Substs), Ty>,
    layouts: FxHashMap<Ty, Rc<bluing_ty::layout::Layout>>,
    pub diagnostics: Vec<Diagnostic>,
}

impl<'e, 'cx> Evaluator<'e, 'cx> {
    /// An evaluator of the program whose bodies' MIR is `built` (simplified
    /// once built, as rustc's `mir_built`).
    pub fn new(
        cx: &'e mut TyCx<'cx>,
        built: &'e BTreeMap<BodyOwner, Body>,
        lints: &'e LintLevels,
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
            built,
            mir: FxHashMap::default(),
            qualifs: QualifCx::new(built),
            lints,
            env,
            globals: Globals::default(),
            consts: FxHashMap::default(),
            statics: FxHashMap::default(),
            promoteds: FxHashMap::default(),
            counters: FxHashMap::default(),
            monomorphized: FxHashMap::default(),
            layouts: FxHashMap::default(),
            diagnostics: Vec::new(),
        }
    }

    /// Evaluates what rustc evaluates in `crates`: free constants,
    /// statics, and the constants their bodies require that do not depend
    /// on generic parameters.
    pub fn evaluate_crates(&mut self, crates: &[CrateId]) {
        let hir = self.cx.hir;
        let in_crates = |module: bluing_hir::ModuleId| crates.contains(&hir.modules[module].krate);
        for (id, c) in hir.consts.iter() {
            if let Container::Module(module) = c.container
                && in_crates(module)
                && self.built.contains_key(&BodyOwner::Const(id))
            {
                let substs = self.cx.interner.substs(Vec::new());
                let _ = self.eval_const(id, substs);
            }
        }
        for (id, s) in hir.statics.iter() {
            if in_crates(s.module) && self.built.contains_key(&BodyOwner::Static(id)) {
                let _ = self.eval_static(id);
            }
        }
        let built = self.built;
        for &owner in built.keys() {
            let Ok(mir) = self.mir_promoted(owner) else {
                continue;
            };
            for constant in &mir.body.required_consts {
                let _ = self.eval_required(&constant.value);
            }
        }
    }

    /// Evaluates `value`, a constant a body requires, unless it depends on
    /// generic parameters.
    fn eval_required(&mut self, value: &ConstantValue) -> EvalResult<()> {
        match *value {
            ConstantValue::Unevaluated { id, substs } if !has_params(self.cx, substs) => {
                self.eval_const(id, substs).map(drop)
            }
            ConstantValue::Promoted {
                owner,
                index,
                substs,
            } if !has_params(self.cx, substs) => self.eval_promoted(owner, index, substs).map(drop),
            _ => Ok(()),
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

    /// The value of the `index`th constant promoted out of `owner`'s body,
    /// for `substs`, evaluated once.
    pub fn eval_promoted(
        &mut self,
        owner: BodyOwner,
        index: Promoted,
        substs: Substs,
    ) -> EvalResult<ConstValue> {
        let key = (owner, index, substs);
        match self.promoteds.get(&key) {
            Some(State::Done(value)) => return value.ok_or(EvalError::ErroneousConstant),
            Some(State::InProgress) => {
                let name = crate::check_consts::owner_name(self.cx, owner);
                return Err(EvalError::Cycle(format!("`{name}::promoted[{}]`", index.0)));
            }
            None => {}
        }
        self.promoteds.insert(key, State::InProgress);
        let result = frame::Interp::evaluate_promoted(self, owner, index, substs);
        let value = self.finish(owner, result);
        self.promoteds.insert(key, State::Done(value));
        value.ok_or(EvalError::ErroneousConstant)
    }

    /// Whether const checking found errors in `owner`'s body.
    pub(crate) fn is_tainted(&self, owner: BodyOwner) -> bool {
        self.qualifs.tainted.contains(&owner)
    }

    /// Whether some constant promoted out of `owner`'s body was evaluated
    /// (so rustc made the promoted bodies' runtime MIR).
    pub(crate) fn promoted_evaluated(&self, owner: BodyOwner) -> bool {
        self.promoteds
            .keys()
            .any(|&(promoted_owner, ..)| promoted_owner == owner)
    }

    /// The bits of the scalar constant `value`, if it can be known without
    /// generic arguments: a value, or a constant item's evaluated (which
    /// reports its errors). Promotion asks this of an index or divisor.
    pub(crate) fn try_eval_scalar(&mut self, value: &ConstantValue) -> Option<u128> {
        match *value {
            ConstantValue::Scalar(bits) => Some(bits),
            ConstantValue::Unevaluated { id, substs } if !has_params(self.cx, substs) => {
                let value = self.eval_const(id, substs).ok()?;
                self.globals.read_scalar_bits(value.alloc)
            }
            _ => None,
        }
    }

    /// The size of a scalar of type `ty`.
    pub(crate) fn scalar_size(&mut self, ty: Ty) -> u64 {
        self.env
            .layout_of(self.cx, ty)
            .expect("a scalar's layout is known")
            .size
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
                            EvalError::NotYetSupported(_) => Code::NotYetSupported,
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
        crate::check_consts::owner_loc(self.cx, owner)
    }

    fn counters(&mut self, owner: BodyOwner, body: &Body) -> Rc<Vec<bool>> {
        self.counters
            .entry((owner, body.promoted))
            .or_insert_with(|| Rc::new(counter::counter_blocks(body)))
            .clone()
    }
}

/// The global memory `alloc` as a place of type `ty`, to read.
pub(crate) fn place_in_global(
    alloc: AllocId,
    ty: Ty,
    layout: Rc<bluing_ty::layout::Layout>,
) -> place::Place {
    place::Place {
        ptr: Pointer::new(Provenance::new(alloc).as_immutable(), 0),
        meta: None,
        ty,
        layout,
    }
}

/// An evaluation's error, and where in its root frame it happened.
#[derive(Debug)]
pub struct Failure {
    pub error: EvalError,
    pub at: Option<(FileId, TextRange)>,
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
