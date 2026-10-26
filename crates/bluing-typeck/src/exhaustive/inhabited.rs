//! Whether a type has values, as far as the code matching on it can see:
//! a struct field that is not visible from the match does not make its
//! struct empty there, as in rustc.

use bluing_hir::hir::Fields;
use bluing_hir::resolve::FieldOwner;
use bluing_ty::ty::{AdtId, Const, Substs, Ty, TyKind};

use super::MatchCx;

impl MatchCx<'_, '_, '_> {
    pub fn is_uninhabited(&mut self, ty: Ty) -> bool {
        // A type that contains itself (through an enum or array, since
        // references are inhabited) has values only through other variants,
        // which the outer check finds; assume it has values here.
        if self.visiting.contains(&ty) {
            return false;
        }
        self.visiting.push(ty);
        let uninhabited = match self.fcx.kind(ty) {
            TyKind::Never => true,
            TyKind::Tuple(list) => {
                let tys = self.fcx.cx.interner.tys(list).to_vec();
                tys.into_iter().any(|ty| self.is_uninhabited(ty))
            }
            TyKind::Array(element, Const::Value(len)) => len > 0 && self.is_uninhabited(element),
            TyKind::Adt(AdtId::Struct(id), substs) => {
                self.fields_uninhabited(FieldOwner::Struct(id), substs, true)
            }
            TyKind::Adt(AdtId::Enum(id), substs) => {
                let variants = self.fcx.cx.hir.enums[id].variants.clone();
                variants.into_iter().all(|variant| {
                    self.fields_uninhabited(FieldOwner::Variant(variant), substs, false)
                })
            }
            _ => false,
        };
        self.visiting.pop();
        uninhabited
    }

    /// Whether some field of `owner` has no values. With `check_visibility`
    /// (for structs; an enum's fields are as visible as the enum), only the
    /// fields visible from the match count.
    pub fn fields_uninhabited(
        &mut self,
        owner: FieldOwner,
        substs: Substs,
        check_visibility: bool,
    ) -> bool {
        let tys = self.owner_field_tys(owner, substs);
        tys.into_iter().enumerate().any(|(index, ty)| {
            let visible = !check_visibility || {
                let vis = self.fcx.cx.resolutions.field_visibilities[&owner][index];
                vis.is_accessible_from(self.fcx.cx.hir, self.fcx.module)
            };
            visible && self.is_uninhabited(ty)
        })
    }

    pub fn owner_field_tys(&mut self, owner: FieldOwner, substs: Substs) -> Vec<Ty> {
        let count = match self.fcx.fields_of(owner) {
            Fields::Record(fields) | Fields::Tuple(fields) => fields.len(),
            Fields::Unit => 0,
        };
        (0..count)
            .map(|index| self.fcx.final_field_ty(owner, index, substs))
            .collect()
    }
}
