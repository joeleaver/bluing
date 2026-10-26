//! Lints rustc reports while checking patterns.

use bluing_base::lint::Lint;
use bluing_hir::body::{LocalId, PatId};
use bluing_hir::hir::Fields;
use bluing_ty::ty::{Ty, TyKind};

use super::MatchCx;
use crate::results::BindingMode;

impl MatchCx<'_, '_, '_> {
    /// A binding by value, not `mut`, named like a unit variant of the enum
    /// it matches, where the variant was probably meant (rustc's
    /// `bindings_with_variant_name`, E0170).
    pub(super) fn check_binding_name(&mut self, pat: PatId, local: LocalId, ty: Ty) {
        let fcx = &mut *self.fcx;
        let by_value = fcx.results.binding_modes.get(pat) == Some(&BindingMode::Move);
        let local_data = &fcx.body.locals[local];
        if !by_value || local_data.mutable {
            return;
        }
        let mut ty = ty;
        while let TyKind::Ref(_, pointee, _) = fcx.kind(ty) {
            ty = pointee;
        }
        let TyKind::Adt(bluing_ty::ty::AdtId::Enum(id), _) = fcx.kind(ty) else {
            return;
        };
        let name = local_data.name.clone();
        let named_like_unit_variant = fcx.cx.hir.enums[id].variants.iter().any(|&variant| {
            let variant = &fcx.cx.hir.variants[variant];
            variant.name == name && matches!(variant.fields, Fields::Unit)
        });
        if named_like_unit_variant {
            let message = format!(
                "pattern binding `{name}` is named the same as one of the variants of the type `{}`",
                fcx.cx.hir.enums[id].name
            );
            let range = fcx.pat_range(pat);
            fcx.lint(range, Lint::BindingsWithVariantName, message);
        }
    }
}
