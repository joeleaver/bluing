//! Whether a type has values, as far as the code matching on it can see:
//! a struct field that is not visible from the match does not make its
//! struct empty there, as in rustc.

use bluing_hir::resolve::FieldOwner;
use bluing_ty::ty::{Substs, Ty};

use super::PatCx;

impl PatCx<'_, '_> {
    pub fn is_uninhabited(&mut self, ty: Ty) -> bool {
        self.env.is_uninhabited(self.cx, self.consts, ty)
    }

    /// Whether some field of the variant `owner` has no values.
    pub fn variant_uninhabited(&mut self, owner: FieldOwner, substs: Substs) -> bool {
        self.env
            .fields_uninhabited(self.cx, self.consts, owner, substs)
    }

    pub fn owner_field_tys(&mut self, owner: FieldOwner, substs: Substs) -> Vec<Ty> {
        self.env.field_tys(self.cx, self.consts, owner, substs)
    }
}
