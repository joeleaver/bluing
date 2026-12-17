//! Which item a use of a trait's associated constant or method means once
//! its types are known, as rustc's `Instance::resolve`: the item of the
//! impl that proves the trait, or the trait's default.

use bluing_hir::hir::{AssocItem, Container};
use bluing_hir::{ConstId, FnId, GenericOwner};
use bluing_ty::TraitRef;
use bluing_ty::ty::Substs;

use bluing_ty::generics::generics_of;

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

/// What a call of a trait's method is once the types are known.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnResolution {
    /// The impl's method, or the trait's default, with its arguments (an
    /// impl's: the impl's, then the method's own).
    Item(FnId, Substs),
    /// A built-in impl proves the trait (`Clone` for a tuple): the method
    /// is one the compiler provides.
    Builtin,
    /// No impl says: the types are not known enough, or the trait is not
    /// implemented.
    Unknown,
}

impl Solver<'_, '_> {
    /// The function a call of `id` with `substs` calls: itself unless it
    /// is a trait's method (whose `substs` are the trait's arguments, then
    /// the method's own).
    pub fn resolve_fn(&mut self, id: FnId, substs: Substs) -> FnResolution {
        let Container::Trait(trait_id) = self.cx.hir.functions[id].container else {
            return FnResolution::Item(id, substs);
        };
        let args = self.cx.interner.args(substs).to_vec();
        let trait_len = generics_of(self.cx.hir, GenericOwner::Trait(trait_id))
            .params
            .len();
        let trait_substs = self.cx.interner.substs(args[..trait_len].to_vec());
        let trait_ref = TraitRef {
            trait_id,
            substs: trait_substs,
        };
        let snapshot = self.infer.snapshot();
        let resolved = match self.pick(trait_ref, 0) {
            Pick::One(Candidate::Impl(impl_id)) => match self.confirm_impl(impl_id, trait_ref) {
                Some((impl_substs, _)) => {
                    let hir = self.cx.hir;
                    let name = &hir.functions[id].name;
                    let method = hir.impls[impl_id]
                        .items
                        .iter()
                        .find_map(|&item| match item {
                            AssocItem::Fn(f) if hir.functions[f].name == *name => Some(f),
                            _ => None,
                        });
                    match method {
                        Some(method) => {
                            let impl_substs = self.resolve_substs(impl_substs);
                            let mut all = self.cx.interner.args(impl_substs).to_vec();
                            all.extend_from_slice(&args[trait_len..]);
                            FnResolution::Item(method, self.cx.interner.substs(all))
                        }
                        // The impl leaves it to the trait's default.
                        None => FnResolution::Item(id, substs),
                    }
                }
                None => FnResolution::Unknown,
            },
            Pick::One(Candidate::Builtin) => FnResolution::Builtin,
            _ => FnResolution::Unknown,
        };
        self.infer.rollback_to(snapshot);
        resolved
    }
}
