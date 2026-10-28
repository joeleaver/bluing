//! Normalizing associated types.

use bluing_hir::hir::AssocItem;
use bluing_ty::TraitRef;
use bluing_ty::fold::{TyFolder, super_fold_ty};
use bluing_ty::predicates::{Predicate, Projection};
use bluing_ty::ty::{AliasTy, Const, InferTy, Interner, Ty, TyKind, TypeFlags};

use super::select::{Candidate, Pick};
use super::{RECURSION_LIMIT, Selection, Solver};

/// What an associated type is, as far as can be told now.
pub enum Projected {
    /// It is this type, if the nested obligations hold.
    Normalized(Ty, Vec<Predicate>),
    /// It is itself: the associated type of a generic parameter known only
    /// through a where clause.
    Rigid,
    /// More must be known about the types first.
    Ambiguous,
    /// No impl or where clause says: the trait is not implemented.
    NotImplemented,
    Overflow,
}

impl Solver<'_, '_> {
    /// What `alias` is.
    pub fn project(&mut self, alias: AliasTy, depth: u32) -> Projected {
        if depth > RECURSION_LIMIT {
            return Projected::Overflow;
        }
        let trait_ref = self.cx.alias_trait_ref(alias);
        let self_ty = self.cx.trait_self_ty(trait_ref);
        let self_ty = self.infer.shallow_resolve(&mut self.cx.interner, self_ty);
        if matches!(
            self.cx.interner.kind(self_ty),
            TyKind::Infer(InferTy::Ty(_))
        ) {
            return Projected::Ambiguous;
        }
        if super::references_error(self.cx, self_ty) {
            return Projected::Normalized(self.cx.interner.error(), Vec::new());
        }
        // A where clause `T: Trait<Item = U>` says what it is.
        let from_env: Vec<Projection> = self
            .param_env
            .iter()
            .filter_map(|predicate| match predicate {
                Predicate::Projection(projection) if projection.alias.item == alias.item => {
                    Some(*projection)
                }
                _ => None,
            })
            .collect();
        for projection in from_env {
            let snapshot = self.infer.snapshot();
            let unified = self
                .infer
                .unify_args(&mut self.cx.interner, projection.alias.substs, alias.substs)
                .is_ok();
            if unified {
                self.infer.commit(snapshot);
                return Projected::Normalized(projection.ty, Vec::new());
            }
            self.infer.rollback_to(snapshot);
        }
        match self.pick(trait_ref, depth) {
            Pick::One(Candidate::Impl(id)) => {
                let Some((substs, nested)) = self.confirm_impl(id, trait_ref) else {
                    return Projected::NotImplemented;
                };
                let name = &self.cx.hir.type_aliases[alias.item].name;
                let value = self.cx.hir.impls[id]
                    .items
                    .iter()
                    .find_map(|&item| match item {
                        AssocItem::TypeAlias(value)
                            if self.cx.hir.type_aliases[value].name == *name =>
                        {
                            Some(value)
                        }
                        _ => None,
                    });
                // A missing item was reported with the impl.
                let ty = match value {
                    Some(value) => {
                        // The impl's lifetimes are new, as its other
                        // arguments are.
                        let ty = self.cx.alias_ty(value);
                        let ty = self.infer.instantiate_regions(&mut self.cx.interner, &[ty])[0];
                        bluing_ty::fold::subst(&mut self.cx.interner, ty, substs)
                    }
                    None => self.cx.interner.error(),
                };
                Projected::Normalized(ty, nested)
            }
            Pick::One(Candidate::Param(_) | Candidate::Builtin) => Projected::Rigid,
            Pick::Ambiguous => Projected::Ambiguous,
            Pick::None => Projected::NotImplemented,
            Pick::Overflow => Projected::Overflow,
        }
    }

    /// `ty` with its associated types normalized as far as can be told now,
    /// and the obligations that come with that: unknown associated types
    /// become inference variables decided by projection obligations.
    pub fn normalize(&mut self, ty: Ty, depth: u32) -> (Ty, Vec<Predicate>) {
        let mut folder = Normalizer {
            solver: self,
            nested: Vec::new(),
            depth,
        };
        let ty = folder.fold_ty(ty);
        (ty, folder.nested)
    }

    /// `value` evaluated if it is an anonymous constant, as rustc's
    /// normalizer evaluates them.
    pub fn normalize_const(&mut self, value: Const) -> Const {
        match value {
            Const::Unevaluated(id) => self.consts.eval_anon_const(self.cx, id),
            _ => value,
        }
    }

    /// `trait_ref` with the associated types in its arguments normalized.
    pub(super) fn normalize_trait_ref(
        &mut self,
        trait_ref: TraitRef,
        depth: u32,
    ) -> (TraitRef, Vec<Predicate>) {
        let mut folder = Normalizer {
            solver: self,
            nested: Vec::new(),
            depth,
        };
        let substs = bluing_ty::fold::fold_substs(&mut folder, trait_ref.substs);
        let nested = folder.nested;
        (
            TraitRef {
                trait_id: trait_ref.trait_id,
                substs,
            },
            nested,
        )
    }

    /// Proves `<T as Trait>::Item == U`.
    pub(super) fn select_projection(&mut self, projection: Projection, depth: u32) -> Selection {
        let mut folder = Normalizer {
            solver: self,
            nested: Vec::new(),
            depth,
        };
        let substs = bluing_ty::fold::fold_substs(&mut folder, projection.alias.substs);
        let mut nested = folder.nested;
        let alias = AliasTy {
            item: projection.alias.item,
            substs,
        };
        let value = match self.project(alias, depth) {
            Projected::Normalized(value, more) => {
                nested.extend(more);
                let (value, more) = self.normalize(value, depth + 1);
                nested.extend(more);
                value
            }
            Projected::Rigid => self.cx.interner.intern(TyKind::Alias(alias)),
            Projected::Ambiguous => return Selection::Ambiguous,
            Projected::NotImplemented => {
                return Selection::Selected(vec![Predicate::Trait(self.cx.alias_trait_ref(alias))]);
            }
            Projected::Overflow => return Selection::Overflow,
        };
        match self
            .infer
            .unify(&mut self.cx.interner, value, projection.ty)
        {
            Ok(()) => Selection::Selected(nested),
            Err(_) => Selection::Unsatisfied,
        }
    }
}

/// Replaces associated types by what they normalize to.
struct Normalizer<'n, 's, 'a> {
    solver: &'n mut Solver<'s, 'a>,
    nested: Vec<Predicate>,
    depth: u32,
}

impl TyFolder for Normalizer<'_, '_, '_> {
    fn interner(&mut self) -> &mut Interner {
        &mut self.solver.cx.interner
    }

    fn fold_const(&mut self, value: Const) -> Const {
        self.solver.normalize_const(value)
    }

    fn fold_ty(&mut self, ty: Ty) -> Ty {
        // Nothing to normalize or resolve.
        let wanted = TypeFlags::HAS_ALIAS
            .union(TypeFlags::HAS_INFER)
            .union(TypeFlags::HAS_CT_UNEVALUATED);
        if !self.solver.cx.interner.flags(ty).intersects(wanted) {
            return ty;
        }
        let ty = self
            .solver
            .infer
            .shallow_resolve(&mut self.solver.cx.interner, ty);
        let folded = super_fold_ty(self, ty);
        let TyKind::Alias(alias) = *self.solver.cx.interner.kind(folded) else {
            return folded;
        };
        match self.solver.project(alias, self.depth) {
            Projected::Normalized(value, nested) => {
                self.nested.extend(nested);
                self.depth += 1;
                let value = self.fold_ty(value);
                self.depth -= 1;
                value
            }
            Projected::Rigid => folded,
            Projected::Ambiguous => {
                let var = self.solver.infer.new_ty_var(&mut self.solver.cx.interner);
                self.nested
                    .push(Predicate::Projection(Projection { alias, ty: var }));
                var
            }
            Projected::NotImplemented | Projected::Overflow => {
                self.nested
                    .push(Predicate::Trait(self.solver.cx.alias_trait_ref(alias)));
                self.solver.cx.interner.error()
            }
        }
    }
}
