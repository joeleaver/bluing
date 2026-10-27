//! What the interfaces of items leak to other crates, as rustc_privacy
//! computes it for effective visibilities: a visitor of the definitions a
//! type or bound names (rustc's `DefIdVisitor`), the effective visibility
//! of an impl (the least of its type's and trait's), and the embargo
//! visitor (`embargo.rs`), which raises what reachable items' interfaces
//! mention to `Reachable`.

mod embargo;

pub use embargo::effective_visibilities;

use std::collections::BTreeMap;
use std::collections::HashSet;

use bluing_hir::effective_vis::{CtorOf, EffectiveVisibilities, EffectiveVisibility, VisDef};
use bluing_hir::hir::Container;
use bluing_hir::resolve::Visibility;
use bluing_hir::{CrateId, DefId, GenericOwner, ImplId};

use crate::TraitRef;
use crate::TyCx;
use crate::generics::generics_of;
use crate::predicates::{Clause, Predicate};
use crate::ty::{AdtId, AliasTy, CallableId, FnSig, GenericArg, Ty, TyKind};

/// Something told the definitions a type or bound names, as rustc's
/// `DefIdVisitor`.
pub(crate) trait DefIdVisitor {
    /// Whether only the outermost definitions count, not the arguments.
    const SHALLOW: bool = false;

    /// Whether associated types are skipped, counted as visible.
    fn skip_assoc_tys(&self) -> bool {
        false
    }

    fn visit_def_id(&mut self, cx: &mut TyCx<'_>, def: VisDef);

    fn skeleton(&mut self) -> Skeleton<'_, Self>
    where
        Self: Sized,
    {
        Skeleton {
            visitor: self,
            visited_tys: HashSet::new(),
        }
    }
}

/// Walks types for a [`DefIdVisitor`], as rustc's `DefIdVisitorSkeleton`.
pub(crate) struct Skeleton<'v, V> {
    visitor: &'v mut V,
    visited_tys: HashSet<Ty>,
}

impl<V: DefIdVisitor> Skeleton<'_, V> {
    pub fn visit_trait(&mut self, cx: &mut TyCx<'_>, trait_ref: TraitRef) {
        self.visitor
            .visit_def_id(cx, VisDef::Def(DefId::Trait(trait_ref.trait_id)));
        if !V::SHALLOW {
            self.visit_substs(cx, trait_ref.substs);
        }
    }

    /// An associated type's trait, then its own arguments.
    fn visit_projection(&mut self, cx: &mut TyCx<'_>, alias: AliasTy) {
        let Container::Trait(trait_id) = cx.hir.type_aliases[alias.item].container else {
            unreachable!("a projection names a trait's associated type")
        };
        let trait_len = generics_of(cx.hir, GenericOwner::Trait(trait_id))
            .params
            .len();
        let args = cx.interner.args(alias.substs).to_vec();
        let trait_substs = cx.interner.substs(args[..trait_len].to_vec());
        self.visit_trait(
            cx,
            TraitRef {
                trait_id,
                substs: trait_substs,
            },
        );
        if !V::SHALLOW {
            for &arg in &args[trait_len..] {
                self.visit_arg(cx, arg);
            }
        }
    }

    pub fn visit_clauses(&mut self, cx: &mut TyCx<'_>, clauses: &[Clause]) {
        for clause in clauses {
            match clause.predicate {
                Predicate::Trait(trait_ref) => self.visit_trait(cx, trait_ref),
                Predicate::Projection(projection) => {
                    self.visit_ty(cx, projection.ty);
                    self.visit_projection(cx, projection.alias);
                }
            }
        }
    }

    fn visit_substs(&mut self, cx: &mut TyCx<'_>, substs: crate::ty::Substs) {
        for arg in cx.interner.args(substs).to_vec() {
            self.visit_arg(cx, arg);
        }
    }

    pub fn visit_arg(&mut self, cx: &mut TyCx<'_>, arg: GenericArg) {
        match arg {
            GenericArg::Ty(ty) => self.visit_ty(cx, ty),
            // Constants name no definitions (an unevaluated one has no
            // arguments of its own).
            GenericArg::Region(_) | GenericArg::Const(_) => {}
        }
    }

    fn visit_sig(&mut self, cx: &mut TyCx<'_>, sig: FnSig) {
        for ty in cx.interner.tys(sig.inputs_and_output).to_vec() {
            self.visit_ty(cx, ty);
        }
    }

    pub fn visit_ty(&mut self, cx: &mut TyCx<'_>, ty: Ty) {
        match cx.interner.kind(ty).clone() {
            TyKind::Adt(adt, _) => {
                let def = match adt {
                    AdtId::Struct(id) => DefId::Struct(id),
                    AdtId::Enum(id) => DefId::Enum(id),
                };
                self.visitor.visit_def_id(cx, VisDef::Def(def));
                if V::SHALLOW {
                    return;
                }
            }
            TyKind::FnDef(callable, _) => {
                let def = match callable {
                    CallableId::Fn(id) => VisDef::Def(DefId::Fn(id)),
                    CallableId::StructCtor(id) => VisDef::Ctor(CtorOf::Struct(id)),
                    CallableId::VariantCtor(id) => VisDef::Ctor(CtorOf::Variant(id)),
                };
                self.visitor.visit_def_id(cx, def);
                if V::SHALLOW {
                    return;
                }
                // The signature, which the type's arguments do not show:
                // `fn() -> Priv {my_func}` is a private type.
                self.visit_callable_sig(cx, callable);
                // And a method's impl type, which an inherent method's
                // arguments do not have.
                if let CallableId::Fn(id) = callable
                    && let Container::Impl(impl_id) = cx.hir.functions[id].container
                {
                    let self_ty = cx.impl_self_ty(impl_id);
                    self.visit_ty(cx, self_ty);
                }
            }
            TyKind::Alias(alias) => {
                if self.visitor.skip_assoc_tys() || !self.visited_tys.insert(ty) {
                    return;
                }
                self.visitor
                    .visit_def_id(cx, VisDef::Def(DefId::TypeAlias(alias.item)));
                if !V::SHALLOW {
                    self.visit_projection(cx, alias);
                }
                return;
            }
            TyKind::Bool
            | TyKind::Char
            | TyKind::Str
            | TyKind::Never
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Ref(..)
            | TyKind::RawPtr(..)
            | TyKind::Array(..)
            | TyKind::Slice(_)
            | TyKind::Tuple(_)
            | TyKind::FnPtr(_)
            | TyKind::Param(_)
            | TyKind::Error => {}
            TyKind::Infer(_) => unreachable!("signatures have no inference variables"),
        }
        if V::SHALLOW {
            return;
        }
        self.super_visit_ty(cx, ty);
    }

    /// Visits the types `ty` is made of.
    fn super_visit_ty(&mut self, cx: &mut TyCx<'_>, ty: Ty) {
        match cx.interner.kind(ty).clone() {
            TyKind::Adt(_, substs) | TyKind::FnDef(_, substs) => self.visit_substs(cx, substs),
            TyKind::Ref(_, inner, _)
            | TyKind::RawPtr(inner, _)
            | TyKind::Array(inner, _)
            | TyKind::Slice(inner) => self.visit_ty(cx, inner),
            TyKind::Tuple(list) => {
                for ty in cx.interner.tys(list).to_vec() {
                    self.visit_ty(cx, ty);
                }
            }
            TyKind::FnPtr(sig) => self.visit_sig(cx, sig),
            TyKind::Alias(alias) => self.visit_substs(cx, alias.substs),
            TyKind::Bool
            | TyKind::Char
            | TyKind::Str
            | TyKind::Never
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::Param(_)
            | TyKind::Infer(_)
            | TyKind::Error => {}
        }
    }

    /// A function's or constructor's signature, in its own parameters.
    fn visit_callable_sig(&mut self, cx: &mut TyCx<'_>, callable: CallableId) {
        match callable {
            CallableId::Fn(id) => {
                let sig = cx.items.fn_sigs[id];
                self.visit_sig(cx, sig);
            }
            CallableId::StructCtor(id) => {
                let fields = cx.items.fields[&bluing_hir::resolve::FieldOwner::Struct(id)].clone();
                for ty in fields {
                    self.visit_ty(cx, ty);
                }
                let output = cx.adt_identity_ty(AdtId::Struct(id));
                self.visit_ty(cx, output);
            }
            CallableId::VariantCtor(id) => {
                let fields = cx.items.fields[&bluing_hir::resolve::FieldOwner::Variant(id)].clone();
                for ty in fields {
                    self.visit_ty(cx, ty);
                }
                let output = cx.adt_identity_ty(AdtId::Enum(cx.hir.variants[id].parent));
                self.visit_ty(cx, output);
            }
        }
    }
}

/// Whether `def` belongs to `krate`: other crates' definitions have no
/// effective visibility here.
pub(crate) fn is_local(cx: &TyCx<'_>, krate: CrateId, def: VisDef) -> bool {
    cx.hir.modules[def.parent_module(cx.hir)].krate == krate
}

/// Finds the least effective visibility of the definitions an impl's type
/// and trait name at their outermost level, as rustc's
/// `EffectiveVisibility::of_impl::<true>` (`FindMin`, shallow): a
/// definition without an effective visibility counts as private.
struct FindMin<'a> {
    krate: CrateId,
    effective_visibilities: &'a EffectiveVisibilities,
    min: EffectiveVisibility,
}

impl DefIdVisitor for FindMin<'_> {
    const SHALLOW: bool = true;

    fn skip_assoc_tys(&self) -> bool {
        true
    }

    fn visit_def_id(&mut self, cx: &mut TyCx<'_>, def: VisDef) {
        if !is_local(cx, self.krate, def) {
            return;
        }
        let effective_vis = match self.effective_visibilities.effective_vis(&def) {
            Some(&vis) => vis,
            None => {
                EffectiveVisibility::from_vis(Visibility::Restricted(def.parent_module(cx.hir)))
            }
        };
        self.min = effective_vis.min(self.min, cx.hir);
    }
}

pub(crate) fn of_impl(
    cx: &mut TyCx<'_>,
    krate: CrateId,
    id: ImplId,
    effective_visibilities: &EffectiveVisibilities,
) -> EffectiveVisibility {
    let mut find = FindMin {
        krate,
        effective_visibilities,
        min: EffectiveVisibility::from_vis(Visibility::Public),
    };
    let self_ty = cx.impl_self_ty(id);
    find.skeleton().visit_ty(cx, self_ty);
    if let Some(trait_ref) = cx.impl_trait_ref(id) {
        find.skeleton().visit_trait(cx, trait_ref);
    }
    find.min
}

/// The impls whose type or trait names each definition at its outermost
/// level, which must be checked again when the definition's effective
/// visibility changes (rustc's `DefIdsToImplsCollector`).
struct DefIdsToImpls<'a> {
    krate: CrateId,
    impl_id: ImplId,
    map: &'a mut BTreeMap<VisDef, Vec<ImplId>>,
}

impl DefIdVisitor for DefIdsToImpls<'_> {
    const SHALLOW: bool = true;

    fn skip_assoc_tys(&self) -> bool {
        true
    }

    fn visit_def_id(&mut self, cx: &mut TyCx<'_>, def: VisDef) {
        if is_local(cx, self.krate, def) {
            let impls = self.map.entry(def).or_default();
            if !impls.contains(&self.impl_id) {
                impls.push(self.impl_id);
            }
        }
    }
}

pub(crate) fn def_ids_to_impls(
    cx: &mut TyCx<'_>,
    krate: CrateId,
    impls: &[ImplId],
) -> BTreeMap<VisDef, Vec<ImplId>> {
    let mut map = BTreeMap::new();
    for &impl_id in impls {
        let mut visitor = DefIdsToImpls {
            krate,
            impl_id,
            map: &mut map,
        };
        let self_ty = cx.impl_self_ty(impl_id);
        visitor.skeleton().visit_ty(cx, self_ty);
        if let Some(trait_ref) = cx.impl_trait_ref(impl_id) {
            visitor.skeleton().visit_trait(cx, trait_ref);
        }
    }
    map
}

/// Calls `f` with each definition `args` name, as rustc's `DefIdVisitor`
/// walks generic arguments: types, the signatures of function items, and
/// the traits of projections.
pub fn visit_arg_defs(
    cx: &mut TyCx<'_>,
    args: &[GenericArg],
    f: &mut dyn FnMut(&mut TyCx<'_>, VisDef),
) {
    struct Visit<'f> {
        f: &'f mut dyn FnMut(&mut TyCx<'_>, VisDef),
    }
    impl DefIdVisitor for Visit<'_> {
        fn visit_def_id(&mut self, cx: &mut TyCx<'_>, def: VisDef) {
            (self.f)(cx, def);
        }
    }
    let mut visitor = Visit { f };
    let mut skeleton = visitor.skeleton();
    for &arg in args {
        skeleton.visit_arg(cx, arg);
    }
}
