//! Which item a use of a trait's associated constant means once its types
//! are known, as rustc's `Instance::resolve`: the constant of the impl
//! that proves the trait, or the trait's default.

use bluing_hir::ConstId;
use bluing_hir::hir::{AssocItem, Container};
use bluing_ty::TraitRef;
use bluing_ty::ty::Substs;

use super::Solver;
use super::select::{Candidate, Pick};

impl Solver<'_, '_> {
    /// The constant that constant `id` with `substs` (its trait's
    /// arguments, if it is a trait's) is, with its own arguments; `None`
    /// when no impl says (the types are not known enough, or the trait is
    /// not implemented).
    pub fn resolve_assoc_const(
        &mut self,
        id: ConstId,
        substs: Substs,
    ) -> Option<(ConstId, Substs)> {
        let Container::Trait(trait_id) = self.cx.hir.consts[id].container else {
            return Some((id, substs));
        };
        let trait_ref = TraitRef { trait_id, substs };
        let snapshot = self.infer.snapshot();
        let resolved = match self.pick(trait_ref, 0) {
            Pick::One(Candidate::Impl(impl_id)) => {
                self.confirm_impl(impl_id, trait_ref)
                    .map(|(impl_substs, _)| {
                        let hir = self.cx.hir;
                        let name = &hir.consts[id].name;
                        let value = hir.impls[impl_id]
                            .items
                            .iter()
                            .find_map(|&item| match item {
                                AssocItem::Const(value) if hir.consts[value].name == *name => {
                                    Some(value)
                                }
                                _ => None,
                            });
                        match value {
                            Some(value) => (value, self.resolve_substs(impl_substs)),
                            // The impl leaves it to the trait's default.
                            None => (id, substs),
                        }
                    })
            }
            _ => None,
        };
        self.infer.rollback_to(snapshot);
        resolved
    }
}
