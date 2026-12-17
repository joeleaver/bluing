//! What rustc checks of an enum's discriminants with its item
//! (`lower_enum_variant_types` and `check_enum`): an implicit discriminant
//! may not overflow (E0370), explicit discriminants need
//! `repr(inttype)` when a variant has fields (E0732), and no two variants
//! share a discriminant (E0081). Checking them evaluates the written ones.

use bluing_base::{Code, Diagnostic};
use bluing_hir::hir::Fields;
use bluing_hir::{CrateId, EnumId};
use bluing_ty::{ConstEval, TyCx, VariantDiscr, checked_add, wrap_incr};

pub fn check(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, crates: &[CrateId]) {
    let hir = cx.hir;
    for (id, e) in hir.enums.iter() {
        if crates.contains(&hir.modules[e.module].krate) {
            check_variant_discriminants(cx, consts, id);
            check_enum(cx, consts, id);
        }
    }
}

/// Evaluates the written discriminants, and reports an implicit one that
/// overflows (rustc's `lower_enum_variant_types`).
fn check_variant_discriminants(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, id: EnumId) {
    let hir = cx.hir;
    let mut prev: Option<i128> = None;
    for &variant in &hir.enums[id].variants {
        let wrapped = prev.map_or(0, wrap_incr);
        let current = match (cx.variant_discr(variant), prev) {
            (VariantDiscr::Explicit(anon), _) => cx.eval_explicit_discr(consts, anon),
            (VariantDiscr::Relative(_), None) => Some(0),
            (VariantDiscr::Relative(_), Some(prev)) => match checked_add(prev, 1) {
                (next, false) => Some(next),
                (_, true) => {
                    let v = &hir.variants[variant];
                    let message = format!(
                        "enum discriminant overflowed on value after {prev}: explicitly set `{} = {wrapped}` if that is desired",
                        v.name
                    );
                    cx.diagnostics.push(Diagnostic::new(
                        v.loc.file,
                        v.loc.range,
                        Code::Overflow,
                        message,
                    ));
                    None
                }
            },
        };
        prev = Some(current.unwrap_or(wrapped));
    }
}

/// rustc's `check_enum`, for what Bluing's enums can have.
fn check_enum(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, id: EnumId) {
    let hir = cx.hir;
    let e = &hir.enums[id];
    // Without `repr(inttype)`, which Bluing does not support.
    let is_unit =
        |variant: &bluing_hir::VariantId| matches!(hir.variants[*variant].fields, Fields::Unit);
    let explicit = |variant: &bluing_hir::VariantId| hir.variants[*variant].discriminant.is_some();
    let non_unit = e.variants.iter().any(|v| !is_unit(v));
    let disr_unit = e.variants.iter().any(|v| is_unit(v) && explicit(v));
    let disr_non_unit = e.variants.iter().any(|v| !is_unit(v) && explicit(v));
    if disr_non_unit || (disr_unit && non_unit) {
        let message = "explicit discriminants on enums with fields need `#[repr(inttype)]`, which Bluing does not support";
        cx.diagnostics.push(Diagnostic::new(
            e.loc.file,
            e.loc.range,
            Code::Unsupported,
            message,
        ));
    }
    detect_discriminant_duplicate(cx, consts, id);
}

/// Reports each discriminant more than one variant has, once (rustc's
/// `detect_discriminant_duplicate`, which reports at the enum).
fn detect_discriminant_duplicate(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, id: EnumId) {
    let e = &cx.hir.enums[id];
    let mut discrs = cx.discriminants(consts, id);
    let mut i = 0;
    while i < discrs.len() {
        let mut duplicate = false;
        let mut o = i + 1;
        while o < discrs.len() {
            if discrs[i] == discrs[o] {
                duplicate = true;
                // As rustc's, which keeps looking past the one it drops.
                discrs.swap_remove(o);
            } else {
                o += 1;
            }
        }
        if duplicate {
            let message = format!("discriminant value `{}` assigned more than once", discrs[i]);
            cx.diagnostics.push(Diagnostic::new(
                e.loc.file,
                e.loc.range,
                Code::Duplicate,
                message,
            ));
        }
        i += 1;
    }
}
