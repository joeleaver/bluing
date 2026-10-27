//! Facts about the final types of a body that the checks after inference
//! (const checking, exhaustiveness) and MIR building ask: whether a type is
//! `Copy`, whether dropping a value of it may run code, whether it has
//! values, and the types of fields and callables.

use bluing_hir::body::{AnonConstKind, BodyOwner};
use bluing_hir::hir::{Container, Fields};
use bluing_hir::resolve::{FieldOwner, ScopeOrigin, SigScope};
use bluing_hir::{CrateId, GenericOwner, Hir, ModuleId};
use bluing_ty::fold::{erase_regions, subst};
use bluing_ty::generics::{Generics, ParamKind, generics_of};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{AdtId, CallableId, Const, GenericArg, ParamIndex, Region, Substs, Ty, TyKind};
use bluing_ty::{ConstEval, TyCx};

use crate::infer::InferCtxt;
use crate::traits::{Solver, lang_predicate, param_env};

/// How many levels of types [`Solver::needs_drop`] and
/// [`Solver::is_freeze`] look through.
const DROP_DEPTH: usize = 64;

impl Solver<'_, '_> {
    /// Whether values of `ty` are copied rather than moved.
    pub fn is_copy(&mut self, ty: Ty) -> bool {
        lang_predicate(self.cx, ty, "copy").is_some_and(|predicate| self.holds(predicate))
    }

    /// Whether dropping a value of `ty` may run a destructor: so far only
    /// type parameters and associated types can have one, as `std` has no
    /// `Drop` yet. A `Copy` type never has one.
    pub fn needs_drop(&mut self, ty: Ty) -> bool {
        self.needs_drop_at(ty, 0)
    }

    fn needs_drop_at(&mut self, ty: Ty, depth: usize) -> bool {
        if depth > DROP_DEPTH || self.is_copy(ty) {
            return false;
        }
        match self.cx.interner.kind(ty).clone() {
            TyKind::Param(_) | TyKind::Alias(_) => true,
            TyKind::Adt(adt, substs) => {
                adt_field_owners(self.cx.hir, adt).into_iter().any(|owner| {
                    (0..field_count(self.cx.hir, owner)).any(|index| {
                        let field = self.field_ty(owner, index, substs);
                        self.needs_drop_at(field, depth + 1)
                    })
                })
            }
            TyKind::Tuple(list) => {
                let tys = self.cx.interner.tys(list).to_vec();
                tys.into_iter().any(|ty| self.needs_drop_at(ty, depth + 1))
            }
            TyKind::Array(_, Const::Value(0)) => false,
            TyKind::Array(element, _) | TyKind::Slice(element) => {
                self.needs_drop_at(element, depth + 1)
            }
            _ => false,
        }
    }

    /// Whether values of `ty` have no interior mutability (rustc's
    /// `Freeze`), which `std` has no type with yet (no `UnsafeCell`): only
    /// a type parameter or an associated type may be such a type.
    pub fn is_freeze(&mut self, ty: Ty) -> bool {
        self.is_freeze_at(ty, 0)
    }

    fn is_freeze_at(&mut self, ty: Ty, depth: usize) -> bool {
        if depth > DROP_DEPTH {
            return true;
        }
        match self.cx.interner.kind(ty).clone() {
            TyKind::Param(_) | TyKind::Alias(_) => false,
            TyKind::Adt(adt, substs) => {
                adt_field_owners(self.cx.hir, adt).into_iter().all(|owner| {
                    (0..field_count(self.cx.hir, owner)).all(|index| {
                        let field = self.field_ty(owner, index, substs);
                        self.is_freeze_at(field, depth + 1)
                    })
                })
            }
            TyKind::Tuple(list) => {
                let tys = self.cx.interner.tys(list).to_vec();
                tys.into_iter().all(|ty| self.is_freeze_at(ty, depth + 1))
            }
            TyKind::Array(element, _) | TyKind::Slice(element) => {
                self.is_freeze_at(element, depth + 1)
            }
            // References and pointers are, whatever they point to.
            _ => true,
        }
    }

    /// The type of field `index` of `owner` for `substs`, normalized, its
    /// lifetimes erased.
    pub fn field_ty(&mut self, owner: FieldOwner, index: usize, substs: Substs) -> Ty {
        let ty = self.cx.items.fields[&owner][index];
        let ty = subst(&mut self.cx.interner, ty, substs);
        self.normalize_erased(ty)
    }

    /// `ty` normalized as far as possible, its lifetimes erased (also those
    /// normalizing makes).
    pub fn normalize_erased(&mut self, ty: Ty) -> Ty {
        let ty = erase_regions(&mut self.cx.interner, ty);
        let ty = self.normalize(ty, 0).0;
        erase_regions(&mut self.cx.interner, ty)
    }

    /// The types of every field of `owner` for `substs`, normalized.
    pub fn field_tys(&mut self, owner: FieldOwner, substs: Substs) -> Vec<Ty> {
        (0..field_count(self.cx.hir, owner))
            .map(|index| self.field_ty(owner, index, substs))
            .collect()
    }

    /// Whether `ty` has no values, as far as code in `module` can see: a
    /// struct field that is not visible there does not make its struct
    /// empty, as in rustc. References always have values.
    pub fn is_uninhabited_from(&mut self, ty: Ty, module: ModuleId) -> bool {
        self.uninhabited(ty, module, &mut Vec::new())
    }

    /// Whether some field of `owner` has no values, as seen from `module`.
    /// Only the visible fields of a struct count; an enum's fields are as
    /// visible as the enum.
    pub fn fields_uninhabited_from(
        &mut self,
        owner: FieldOwner,
        substs: Substs,
        module: ModuleId,
    ) -> bool {
        self.fields_uninhabited(owner, substs, module, &mut Vec::new())
    }

    fn uninhabited(&mut self, ty: Ty, module: ModuleId, visiting: &mut Vec<Ty>) -> bool {
        // A type that contains itself (through an enum or array, since
        // references are inhabited) has values only through other variants,
        // which the outer check finds; assume it has values here.
        if visiting.contains(&ty) {
            return false;
        }
        visiting.push(ty);
        let uninhabited = match self.cx.interner.kind(ty).clone() {
            TyKind::Never => true,
            TyKind::Tuple(list) => {
                let tys = self.cx.interner.tys(list).to_vec();
                tys.into_iter()
                    .any(|ty| self.uninhabited(ty, module, visiting))
            }
            TyKind::Array(element, Const::Value(len)) => {
                len > 0 && self.uninhabited(element, module, visiting)
            }
            TyKind::Adt(AdtId::Struct(id), substs) => {
                self.fields_uninhabited(FieldOwner::Struct(id), substs, module, visiting)
            }
            TyKind::Adt(AdtId::Enum(id), substs) => {
                let variants = self.cx.hir.enums[id].variants.clone();
                variants.into_iter().all(|variant| {
                    self.fields_uninhabited(FieldOwner::Variant(variant), substs, module, visiting)
                })
            }
            _ => false,
        };
        visiting.pop();
        uninhabited
    }

    fn fields_uninhabited(
        &mut self,
        owner: FieldOwner,
        substs: Substs,
        module: ModuleId,
        visiting: &mut Vec<Ty>,
    ) -> bool {
        let check_visibility = matches!(owner, FieldOwner::Struct(_));
        let tys = self.field_tys(owner, substs);
        tys.into_iter().enumerate().any(|(index, ty)| {
            let visible = !check_visibility || {
                let vis = self.cx.resolutions.field_visibilities[&owner][index];
                vis.is_accessible_from(self.cx.hir, module)
            };
            visible && self.uninhabited(ty, module, visiting)
        })
    }

    /// The parameter and return types of a function or constructor for
    /// `substs`, normalized.
    pub fn callable_sig(&mut self, callable: CallableId, substs: Substs) -> (Vec<Ty>, Ty) {
        let hir = self.cx.hir;
        let (owner, adt) = match callable {
            CallableId::Fn(id) => {
                let sig = self.cx.items.fn_sigs[id];
                let all = self.cx.interner.tys(sig.inputs_and_output).to_vec();
                let mut all: Vec<Ty> = all
                    .into_iter()
                    .map(|ty| {
                        let ty = subst(&mut self.cx.interner, ty, substs);
                        self.normalize_erased(ty)
                    })
                    .collect();
                let output = all.pop().expect("a signature has a return type");
                return (all, output);
            }
            CallableId::StructCtor(id) => (FieldOwner::Struct(id), AdtId::Struct(id)),
            CallableId::VariantCtor(id) => (
                FieldOwner::Variant(id),
                AdtId::Enum(hir.variants[id].parent),
            ),
        };
        let inputs = self.field_tys(owner, substs);
        (inputs, self.cx.interner.intern(TyKind::Adt(adt, substs)))
    }
}

/// The structs and variants whose fields make up values of `adt`.
pub fn adt_field_owners(hir: &Hir, adt: AdtId) -> Vec<FieldOwner> {
    match adt {
        AdtId::Struct(id) => vec![FieldOwner::Struct(id)],
        AdtId::Enum(id) => hir.enums[id]
            .variants
            .iter()
            .map(|&variant| FieldOwner::Variant(variant))
            .collect(),
    }
}

/// How many fields `owner` has.
pub fn field_count(hir: &Hir, owner: FieldOwner) -> usize {
    let fields = match owner {
        FieldOwner::Struct(id) => &hir.structs[id].fields,
        FieldOwner::Variant(id) => &hir.variants[id].fields,
    };
    match fields {
        Fields::Record(fields) | Fields::Tuple(fields) => fields.len(),
        Fields::Unit => 0,
    }
}

/// The module a body's code is in, and the item whose generics it sees.
/// An anonymous constant sees none, as rustc's under `min_const_generics`,
/// but a repeat count sees those of the code around it.
pub fn body_context(cx: &TyCx<'_>, owner: BodyOwner) -> (ModuleId, Option<GenericOwner>) {
    let hir = cx.hir;
    match owner {
        BodyOwner::Fn(id) => (
            container_module(hir, hir.functions[id].container),
            Some(GenericOwner::Fn(id)),
        ),
        BodyOwner::Const(id) => {
            let container = hir.consts[id].container;
            (
                container_module(hir, container),
                container_generics(container),
            )
        }
        BodyOwner::Static(id) => (hir.statics[id].module, None),
        BodyOwner::AnonConst(id) => {
            let c = &cx.anon_consts[id];
            let (module, generics) = match c.parent {
                ScopeOrigin::Signature(owner) => signature_context(hir, owner),
                ScopeOrigin::Body(parent) => body_context(cx, parent),
                ScopeOrigin::Module => unreachable!("anonymous constants are in items"),
            };
            let generics = generics.filter(|_| c.kind == AnonConstKind::RepeatCount);
            (module, generics)
        }
    }
}

/// The module of the item whose signature `owner` is, and its generics.
fn signature_context(hir: &Hir, owner: SigScope) -> (ModuleId, Option<GenericOwner>) {
    match owner {
        SigScope::Struct(id) => (hir.structs[id].module, Some(GenericOwner::Struct(id))),
        SigScope::Enum(id) => (hir.enums[id].module, Some(GenericOwner::Enum(id))),
        SigScope::Trait(id) => (hir.traits[id].module, Some(GenericOwner::Trait(id))),
        SigScope::Impl(id) | SigScope::ImplSelfTy(id) => {
            (hir.impls[id].module, Some(GenericOwner::Impl(id)))
        }
        SigScope::Fn(id) => (
            container_module(hir, hir.functions[id].container),
            Some(GenericOwner::Fn(id)),
        ),
        SigScope::TypeAlias(id) => (
            container_module(hir, hir.type_aliases[id].container),
            Some(GenericOwner::TypeAlias(id)),
        ),
        SigScope::Const(id) => {
            let container = hir.consts[id].container;
            (
                container_module(hir, container),
                container_generics(container),
            )
        }
        SigScope::Static(id) => (hir.statics[id].module, None),
    }
}

/// The generics an item in `container` sees of it.
fn container_generics(container: Container) -> Option<GenericOwner> {
    match container {
        Container::Module(_) => None,
        Container::Trait(t) => Some(GenericOwner::Trait(t)),
        Container::Impl(i) => Some(GenericOwner::Impl(i)),
    }
}

/// The module an item in `container` is in.
pub fn container_module(hir: &Hir, container: Container) -> ModuleId {
    match container {
        Container::Module(module) => module,
        Container::Trait(t) => hir.traits[t].module,
        Container::Impl(i) => hir.impls[i].module,
    }
}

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
