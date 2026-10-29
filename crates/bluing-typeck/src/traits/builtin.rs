//! The impls the compiler provides itself: `Sized` for every type whose
//! size is known, and `Copy` and `Clone` for tuples, arrays and function
//! types. (The standard library implements them for the other types.)

use bluing_hir::resolve::FieldOwner;
use bluing_ty::TraitRef;
use bluing_ty::fold::{EraseRegions, TyFolder};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{AdtId, GenericArg, InferTy, Ty, TyKind};

use super::Solver;

impl Solver<'_, '_> {
    /// Whether `trait_ref` is of `Sized`, `Copy` or `Clone`.
    pub(super) fn is_builtin_trait(&self, trait_ref: TraitRef) -> bool {
        ["sized", "copy", "clone"]
            .iter()
            .any(|name| self.cx.lang_trait(name) == Some(trait_ref.trait_id))
    }

    /// The nested obligations of the built-in impl for `trait_ref`, if
    /// there is one.
    pub(super) fn builtin_nested(&mut self, trait_ref: TraitRef) -> Option<Vec<Predicate>> {
        let self_ty = self.cx.trait_self_ty(trait_ref);
        let self_ty = self.infer.shallow_resolve(&mut self.cx.interner, self_ty);
        let kind = self.cx.interner.kind(self_ty).clone();
        let on = |solver: &mut Self, ty: Ty| {
            let substs = solver.cx.interner.substs(vec![GenericArg::Ty(ty)]);
            Predicate::Trait(TraitRef {
                trait_id: trait_ref.trait_id,
                substs,
            })
        };
        if Some(trait_ref.trait_id) == self.cx.lang_trait("sized") {
            return match kind {
                TyKind::Str
                | TyKind::Slice(_)
                | TyKind::Param(_)
                | TyKind::Alias(_)
                | TyKind::Infer(InferTy::Ty(_)) => None,
                // A tuple or struct is as sized as its last field.
                TyKind::Tuple(list) => Some(match self.cx.interner.tys(list).last() {
                    Some(&last) => vec![on(self, last)],
                    None => Vec::new(),
                }),
                // What its last field needs, without normalizing it (rustc's
                // `adt_sized_constraint`).
                TyKind::Adt(AdtId::Struct(_), _) => Some(match self.sized_constraint(self_ty) {
                    Some(ty) => vec![on(self, ty)],
                    None => Vec::new(),
                }),
                _ => Some(Vec::new()),
            };
        }
        let is_copy_or_clone = ["copy", "clone"]
            .iter()
            .any(|name| self.cx.lang_trait(name) == Some(trait_ref.trait_id));
        if !is_copy_or_clone {
            return None;
        }
        match kind {
            TyKind::Tuple(list) => {
                let tys = self.cx.interner.tys(list).to_vec();
                Some(tys.into_iter().map(|ty| on(self, ty)).collect())
            }
            TyKind::Array(element, _) => Some(vec![on(self, element)]),
            TyKind::FnDef(..) | TyKind::FnPtr(_) | TyKind::Never => Some(Vec::new()),
            _ => None,
        }
    }

    /// The type that must be `Sized` for `ty` to be, if any (rustc's
    /// `sized_constraint_for_ty`): a struct's comes from its last field,
    /// whose type is not normalized, so an array length in it is not
    /// evaluated (an array is always sized).
    fn sized_constraint(&mut self, ty: Ty) -> Option<Ty> {
        match self.cx.interner.kind(ty).clone() {
            TyKind::Str | TyKind::Slice(_) => Some(ty),
            TyKind::Tuple(list) => {
                let last = self.cx.interner.tys(list).last().copied()?;
                self.sized_constraint(last)
            }
            TyKind::Adt(AdtId::Struct(id), substs) => {
                let owner = FieldOwner::Struct(id);
                let last = self.cx.items.fields[&owner].last().copied()?;
                let last = bluing_ty::fold::subst(&mut self.cx.interner, last, substs);
                let last = EraseRegions::new(&mut self.cx.interner).fold_ty(last);
                self.sized_constraint(last)
            }
            TyKind::Param(_) | TyKind::Alias(_) | TyKind::Error => Some(ty),
            _ => None,
        }
    }
}
