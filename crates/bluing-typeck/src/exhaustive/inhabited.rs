//! Whether a type has values, as far as the code matching on it can see:
//! a struct field that is not visible from the match does not make its
//! struct empty there, as in rustc.

use bluing_hir::resolve::FieldOwner;
use bluing_ty::ty::{Substs, Ty};

use super::MatchCx;

impl MatchCx<'_, '_, '_> {
    pub fn is_uninhabited(&mut self, ty: Ty) -> bool {
        let module = self.fcx.module;
        self.fcx.solver().is_uninhabited_from(ty, module)
    }

    /// Whether some field of the variant `owner` has no values.
    pub fn variant_uninhabited(&mut self, owner: FieldOwner, substs: Substs) -> bool {
        let module = self.fcx.module;
        self.fcx
            .solver()
            .fields_uninhabited_from(owner, substs, module)
    }

    pub fn owner_field_tys(&mut self, owner: FieldOwner, substs: Substs) -> Vec<Ty> {
        self.fcx.solver().field_tys(owner, substs)
    }
}
