//! A type-checked body's environment (its module and where clauses), for
//! asking about its types once type checking is done: in MIR building and
//! later phases.

use bluing_hir::body::BodyOwner;
use bluing_hir::resolve::FieldOwner;
use bluing_hir::{CrateId, GenericOwner, ModuleId};
use bluing_ty::generics::{Generics, ParamKind, generics_of};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{CallableId, Const, GenericArg, ParamIndex, Region, Substs, Ty, TyKind};
use bluing_ty::{ConstEval, TyCx};

use crate::facts::body_context;
use crate::infer::InferCtxt;
use crate::traits::{Solver, param_env};

/// The where clauses of a type-checked body, for asking about its types
/// once type checking is done: in MIR building and later phases.
pub struct BodyEnv {
    module: ModuleId,
    crate_id: CrateId,
    generics: Generics,
    param_env: Vec<Predicate>,
    infer: InferCtxt,
}

impl BodyEnv {
    pub fn new(cx: &mut TyCx<'_>, owner: BodyOwner) -> BodyEnv {
        let (module, generic_owner) = body_context(cx, owner);
        let (generics, param_env) = match generic_owner {
            Some(generic_owner) => (
                generics_of(cx.hir, generic_owner),
                param_env(cx, generic_owner),
            ),
            None => (Generics::default(), Vec::new()),
        };
        BodyEnv {
            module,
            crate_id: cx.hir.modules[module].krate,
            generics,
            param_env,
            infer: InferCtxt::default(),
        }
    }

    /// The environment of item `owner`'s own where clauses (in `module`).
    pub fn for_item(cx: &mut TyCx<'_>, owner: GenericOwner, module: ModuleId) -> BodyEnv {
        BodyEnv {
            module,
            crate_id: cx.hir.modules[module].krate,
            generics: generics_of(cx.hir, owner),
            param_env: param_env(cx, owner),
            infer: InferCtxt::default(),
        }
    }

    /// The environment of code in `module` without where clauses: for
    /// types without parameters.
    pub fn for_module(cx: &TyCx<'_>, module: ModuleId) -> BodyEnv {
        BodyEnv {
            module,
            crate_id: cx.hir.modules[module].krate,
            generics: Generics::default(),
            param_env: Vec::new(),
            infer: InferCtxt::default(),
        }
    }

    /// The module the body is in.
    pub fn module(&self) -> ModuleId {
        self.module
    }

    pub fn generics(&self) -> &Generics {
        &self.generics
    }

    /// The body's generic parameters as its arguments (rustc's identity
    /// substitution), lifetimes erased as in final types.
    pub fn identity_substs(&self, cx: &mut TyCx<'_>) -> Substs {
        let args = (self.generics.params.iter().enumerate())
            .map(|(index, param)| {
                let index = ParamIndex(index as u32);
                match param.kind {
                    ParamKind::Lifetime => GenericArg::Region(Region::Erased),
                    ParamKind::Type { .. } => {
                        GenericArg::Ty(cx.interner.intern(TyKind::Param(index)))
                    }
                    ParamKind::Const { .. } => GenericArg::Const(Const::Param(index)),
                }
            })
            .collect();
        cx.interner.substs(args)
    }

    fn solver<'s, 'a>(
        &'s mut self,
        cx: &'s mut TyCx<'a>,
        consts: &'s mut dyn ConstEval,
    ) -> Solver<'s, 'a> {
        Solver {
            cx,
            consts,
            infer: &mut self.infer,
            param_env: &self.param_env,
            generics: &self.generics,
            crate_id: self.crate_id,
            intercrate: false,
        }
    }

    /// See [`Solver::is_copy`].
    pub fn is_copy(&mut self, cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, ty: Ty) -> bool {
        self.solver(cx, consts).is_copy(ty)
    }

    /// See [`Solver::needs_drop`].
    pub fn needs_drop(&mut self, cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, ty: Ty) -> bool {
        self.solver(cx, consts).needs_drop(ty)
    }

    /// See [`Solver::is_freeze`].
    pub fn is_freeze(&mut self, cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, ty: Ty) -> bool {
        self.solver(cx, consts).is_freeze(ty)
    }

    /// Whether `ty` has no values, as seen from the body's module.
    pub fn is_uninhabited(
        &mut self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        ty: Ty,
    ) -> bool {
        let module = self.module;
        self.solver(cx, consts).is_uninhabited_from(ty, module)
    }

    /// Whether some field of `owner` has no values, as seen from the
    /// body's module.
    pub fn fields_uninhabited(
        &mut self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        owner: FieldOwner,
        substs: Substs,
    ) -> bool {
        let module = self.module;
        (self.solver(cx, consts)).fields_uninhabited_from(owner, substs, module)
    }

    /// See [`Solver::holds`].
    pub fn holds(
        &mut self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        predicate: Predicate,
    ) -> bool {
        self.solver(cx, consts).holds(predicate)
    }

    /// See [`Solver::holds_unless_std_pending`].
    pub fn holds_unless_std_pending(
        &mut self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        predicate: Predicate,
    ) -> Option<bool> {
        self.solver(cx, consts).holds_unless_std_pending(predicate)
    }

    /// See [`Solver::field_tys`].
    pub fn field_tys(
        &mut self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        owner: FieldOwner,
        substs: Substs,
    ) -> Vec<Ty> {
        self.solver(cx, consts).field_tys(owner, substs)
    }

    /// See [`Solver::field_ty`].
    pub fn field_ty(
        &mut self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        owner: FieldOwner,
        index: usize,
        substs: Substs,
    ) -> Ty {
        self.solver(cx, consts).field_ty(owner, index, substs)
    }

    /// See [`Solver::callable_sig`].
    pub fn callable_sig(
        &mut self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        callable: CallableId,
        substs: Substs,
    ) -> (Vec<Ty>, Ty) {
        self.solver(cx, consts).callable_sig(callable, substs)
    }

    /// See [`Solver::resolve_assoc_const`].
    pub fn resolve_assoc_const(
        &mut self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        id: bluing_hir::ConstId,
        substs: Substs,
    ) -> Option<(bluing_hir::ConstId, Substs)> {
        self.solver(cx, consts).resolve_assoc_const(id, substs)
    }

    /// See [`Solver::resolve_fn`].
    pub fn resolve_fn(
        &mut self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        id: bluing_hir::FnId,
        substs: Substs,
    ) -> crate::traits::FnResolution {
        self.solver(cx, consts).resolve_fn(id, substs)
    }

    /// `ty` with its associated types normalized as far as the body's
    /// where clauses allow, and lifetimes erased.
    pub fn normalize(&mut self, cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, ty: Ty) -> Ty {
        self.solver(cx, consts).normalize_erased(ty)
    }

    /// The layout of `ty` with the body's where clauses.
    pub fn layout_of(
        &mut self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        ty: Ty,
    ) -> Result<std::rc::Rc<bluing_ty::layout::Layout>, bluing_ty::layout::LayoutError> {
        self.solver(cx, consts).layout_of(ty)
    }
}
