//! Items of traits named by path: through the trait (`Trait::item`, its
//! `Self` inferred), a qualified path (`<T as Trait>::item`), the bounds of
//! a generic parameter (`T::item`, `Self::item` in a trait), or a type and
//! the traits in scope (`Point::default`).

use bluing_base::{Code, TextRange};
use bluing_hir::hir::{AssocItem, Path};
use bluing_hir::resolve::Res;
use bluing_hir::{Name, TraitId};
use bluing_ty::TraitRef;
use bluing_ty::lower::{LowerCtx, PathSource, Placeholder, RegionMode};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{GenericArg, Substs, Ty};

use crate::assoc::TypeRelative;
use crate::fn_ctxt::FnCtxt;

impl FnCtxt<'_, '_> {
    /// The function or constant `name` of a trait, for `substs`, which the
    /// code at `range` then requires the trait to be implemented for.
    pub(crate) fn trait_assoc(
        &mut self,
        range: TextRange,
        trait_id: TraitId,
        substs: Substs,
        name: &Name,
    ) -> Option<TypeRelative> {
        match self.trait_item(trait_id, name, false) {
            Some(AssocItem::TypeAlias(_)) => {
                let message = format!("expected a value, found the associated type `{name}`");
                self.error(range, Code::WrongKind, message);
                None
            }
            Some(item) => {
                self.register(Predicate::Trait(TraitRef { trait_id, substs }), range);
                Some(TypeRelative::TraitItem(item, substs))
            }
            None => {
                let message = format!(
                    "cannot find function or associated item `{name}` in trait `{}`",
                    self.cx.hir.traits[trait_id].name
                );
                self.error(range, Code::Unresolved, message);
                None
            }
        }
    }

    /// `T::item`: the item of the trait among the bounds of `self_ty` that
    /// has one named `name`.
    pub(crate) fn bound_assoc(
        &mut self,
        range: TextRange,
        self_ty: Ty,
        name: &Name,
    ) -> Option<TypeRelative> {
        let traits: Vec<TraitId> = self
            .bound_traits(self_ty)
            .into_iter()
            .filter(|&trait_id| {
                matches!(
                    self.trait_item(trait_id, name, false),
                    Some(AssocItem::Fn(_) | AssocItem::Const(_))
                )
            })
            .collect();
        match traits.as_slice() {
            [trait_id] => {
                let substs = self.trait_substs_for(*trait_id, self_ty);
                self.trait_assoc(range, *trait_id, substs, name)
            }
            [] => {
                self.missing_assoc(range, self_ty, name);
                None
            }
            _ => {
                let message = format!("multiple applicable items named `{name}` in the bounds");
                self.error(range, Code::Ambiguous, message);
                None
            }
        }
    }

    /// `Type::item` from a trait in scope that `Type` may implement, when no
    /// inherent impl has it.
    pub(crate) fn scope_trait_assoc(
        &mut self,
        range: TextRange,
        self_ty: Ty,
        name: &Name,
        base: Res,
    ) -> Option<TypeRelative> {
        let in_scope = crate::scope::traits_in_scope(self.cx, self.module);
        let mut found = Vec::new();
        for trait_id in in_scope {
            if !matches!(
                self.trait_item(trait_id, name, false),
                Some(AssocItem::Fn(_) | AssocItem::Const(_))
            ) {
                continue;
            }
            let snapshot = self.infer.snapshot();
            let substs = self.trait_substs_for(trait_id, self_ty);
            let may_hold = self
                .solver()
                .may_hold(Predicate::Trait(TraitRef { trait_id, substs }));
            self.infer.rollback_to(snapshot);
            if may_hold {
                found.push(trait_id);
            }
        }
        match found.as_slice() {
            [trait_id] => {
                let substs = self.trait_substs_for(*trait_id, self_ty);
                self.trait_assoc(range, *trait_id, substs, name)
            }
            [] => {
                if let Res::PrimTy(_) = base {
                    let message = "associated items of primitive types come with the standard library and are not supported yet";
                    self.error(range, Code::NotYetSupported, message);
                } else {
                    self.missing_assoc(range, self_ty, name);
                }
                None
            }
            _ => {
                let message = format!("multiple applicable items named `{name}` in scope");
                self.error(range, Code::Ambiguous, message);
                None
            }
        }
    }

    /// Arguments for a trait with `self_ty` as its `Self` and fresh variables
    /// for its other parameters.
    fn trait_substs_for(&mut self, trait_id: TraitId, self_ty: Ty) -> Substs {
        let owner = bluing_hir::GenericOwner::Trait(trait_id);
        let fresh = crate::traits::fresh_substs(self.cx, &mut self.infer, owner);
        let mut args = self.cx.interner.args(fresh).to_vec();
        args[0] = GenericArg::Ty(self_ty);
        self.cx.interner.substs(args)
    }

    /// The trait reference of `<self_ty as Trait<..>>`, written in the body.
    pub(crate) fn lower_body_trait_ref(&mut self, self_ty: Ty, path: &Path) -> Option<TraitRef> {
        let infer = &mut self.infer;
        let mut fresh = |interner: &mut bluing_ty::ty::Interner| infer.new_ty_var(interner);
        let mut cx = LowerCtx::new(
            self.body.file,
            PathSource::Body(self.body),
            Some(&self.generics),
            RegionMode::Erased,
            Placeholder::Infer(&mut fresh),
        );
        let trait_ref = self.cx.lower_trait_bound(&mut cx, self_ty, path, None)?;
        let substs = bluing_ty::fold::fold_substs(
            &mut bluing_ty::fold::EraseRegions(&mut self.cx.interner),
            trait_ref.substs,
        );
        Some(TraitRef {
            trait_id: trait_ref.trait_id,
            substs,
        })
    }

    /// The type a primitive type path names.
    pub(crate) fn prim_ty(&mut self, prim: bluing_hir::resolve::PrimTy) -> Ty {
        self.cx.prim_ty(prim)
    }
}
