//! rustc's `check_region_bounds_on_impl_item` for methods: an impl's method
//! must have as many early-bound lifetimes as its trait's (E0195), since
//! early-bound lifetimes are generic parameters and late-bound ones are
//! not.

use bluing_base::{Code, Diagnostic, TextRange};
use bluing_hir::{FnId, GenericOwner, GenericParamId};
use bluing_ty::TyCx;
use bluing_ty::generics::{ParamKind, generics_of, hir_params};
use bluing_ty::ty::{BoundRegionKind, Region};

/// Whether the impl method `impl_fn` has as many early-bound lifetimes as
/// its trait's `trait_fn`; reports E0195 if not.
pub(crate) fn check_region_bounds_on_impl_fn(
    cx: &mut TyCx<'_>,
    trait_fn: FnId,
    impl_fn: FnId,
) -> bool {
    let early = |cx: &TyCx<'_>, id: FnId| {
        let generics = generics_of(cx.hir, GenericOwner::Fn(id));
        (generics.own().iter())
            .filter_map(|param| (param.kind == ParamKind::Lifetime).then_some(param.id))
            .flatten()
            .collect::<Vec<GenericParamId>>()
    };
    let (trait_early, impl_early) = (early(cx, trait_fn), early(cx, impl_fn));
    if trait_early.len() == impl_early.len() {
        return true;
    }
    let f = &cx.hir.functions[impl_fn];
    let file = f.loc.file;
    // rustc's `check_region_late_boundedness`: the lifetimes that are
    // early-bound on one side and late-bound on the other, where the
    // signatures are alike but for lifetimes.
    let trait_sig = cx.items.fn_sigs[trait_fn];
    let impl_sig = cx.items.fn_sigs[impl_fn];
    let trait_tys = cx.interner.tys(trait_sig.inputs_and_output).to_vec();
    let impl_tys = cx.interner.tys(impl_sig.inputs_and_output).to_vec();
    let mut pairs = Vec::new();
    let alike = trait_tys.len() == impl_tys.len()
        && (trait_tys.iter().zip(&impl_tys))
            .all(|(&a, &b)| crate::impl_check::region_pairs(cx, a, b, &mut pairs));
    let mut mismatched: Vec<GenericParamId> = Vec::new();
    if alike {
        // Early in the impl, late in the trait.
        for &param in &impl_early {
            let index = bluing_ty::generics::param_index(cx.hir, param);
            let late_in_trait = pairs.iter().any(|&(t, i)| {
                i == Region::Param(index)
                    && matches!(t, Region::Bound(_, bound) if bound.kind != BoundRegionKind::Anon)
            });
            if late_in_trait && !mismatched.contains(&param) {
                mismatched.push(param);
            }
        }
        // Late in the impl, early in the trait.
        for &param in &trait_early {
            let index = bluing_ty::generics::param_index(cx.hir, param);
            for &(t, i) in &pairs {
                if t == Region::Param(index)
                    && let Region::Bound(_, bound) = i
                    && let BoundRegionKind::Named(impl_param) = bound.kind
                    && !mismatched.contains(&impl_param)
                {
                    mismatched.push(impl_param);
                }
            }
        }
    }
    let (range, message) = match mismatched.first() {
        Some(param) => (
            hir_params(cx.hir, param.owner).params[param.index as usize].range,
            "lifetime parameters do not match the trait definition".to_string(),
        ),
        None => (
            f.generics
                .range
                .unwrap_or_else(|| TextRange::empty(f.loc.range.end())),
            format!(
                "lifetime parameters or bounds on method `{}` do not match the trait declaration",
                f.name
            ),
        ),
    };
    cx.diagnostics
        .push(Diagnostic::new(file, range, Code::TraitImpl, message));
    false
}
