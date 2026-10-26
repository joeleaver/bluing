//! Elaboration: what a trait bound implies. `T: Trait` implies the
//! trait's supertraits and other bounds on `Self`, and the bounds of its
//! associated types, for `T`.

use bluing_hir::GenericOwner;
use bluing_hir::TraitId;

use crate::TyCx;
use crate::coherence::TraitRef;
use crate::predicates::Predicate;
use crate::ty::{ParamIndex, Ty, TyKind};

impl TyCx<'_> {
    /// What `Self: Trait` implies, in terms of the trait's parameters:
    /// supertraits and other bounds on `Self`, and the bounds of the
    /// trait's associated types.
    pub fn implied_predicates(&mut self, id: TraitId) -> Vec<Predicate> {
        let clauses = self.own_predicates(GenericOwner::Trait(id));
        clauses
            .into_iter()
            .map(|clause| clause.predicate)
            .filter(|predicate| {
                let self_ty = match predicate {
                    Predicate::Trait(trait_ref) => self.trait_self_ty(*trait_ref),
                    Predicate::Projection(projection) => self.alias_self_ty(projection.alias),
                };
                self.is_trait_self(self_ty)
            })
            .collect()
    }

    /// Whether `ty` is a trait's `Self`, or one of its associated types
    /// (`Self::Item`, `<Self::Item as Other>::Output`, ...).
    fn is_trait_self(&mut self, ty: Ty) -> bool {
        match *self.interner.kind(ty) {
            TyKind::Param(ParamIndex(0)) => true,
            TyKind::Alias(alias) => {
                let self_ty = self.alias_self_ty(alias);
                self.is_trait_self(self_ty)
            }
            _ => false,
        }
    }

    /// The supertraits of a trait, as trait references on its `Self`.
    pub fn super_traits(&mut self, id: TraitId) -> Vec<TraitRef> {
        self.implied_predicates(id)
            .into_iter()
            .filter_map(|predicate| match predicate {
                Predicate::Trait(trait_ref) => Some(trait_ref),
                Predicate::Projection(_) => None,
            })
            .filter(|trait_ref| {
                let self_ty = self.trait_self_ty(*trait_ref);
                matches!(self.interner.kind(self_ty), TyKind::Param(ParamIndex(0)))
            })
            .collect()
    }

    /// `predicates` with everything they imply, transitively.
    pub fn elaborate(&mut self, predicates: Vec<Predicate>) -> Vec<Predicate> {
        let mut all = Vec::new();
        let mut stack = predicates;
        stack.reverse();
        while let Some(predicate) = stack.pop() {
            if all.contains(&predicate) {
                continue;
            }
            all.push(predicate);
            if let Predicate::Trait(trait_ref) = predicate {
                for implied in self.implied_predicates(trait_ref.trait_id) {
                    stack.push(implied.subst(self, trait_ref.substs));
                }
            }
        }
        all
    }

    /// `trait_refs` with every trait reference they imply, transitively.
    pub fn elaborate_traits(&mut self, trait_refs: Vec<TraitRef>) -> Vec<TraitRef> {
        let predicates = trait_refs.into_iter().map(Predicate::Trait).collect();
        self.elaborate(predicates)
            .into_iter()
            .filter_map(|predicate| match predicate {
                Predicate::Trait(trait_ref) => Some(trait_ref),
                Predicate::Projection(_) => None,
            })
            .collect()
    }
}
