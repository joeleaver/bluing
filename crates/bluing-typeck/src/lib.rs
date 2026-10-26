//! Type inference and checking of bodies.
//!
//! [`typeck`] checks every function body and constant initializer against
//! the signatures `bluing-ty` collected, and records the type of every
//! expression, pattern and local. What milestone 3a covers is listed in
//! DESIGN.md; anything beyond it is reported as not supported yet.

mod adt;
mod assoc;
mod assoc_trait;
mod autoderef;
mod call;
mod cast;
mod coerce;
mod coherence;
mod const_check;
mod control;
mod exhaustive;
mod expr;
mod finish;
mod fn_ctxt;
mod impl_check;
mod infer;
mod matching;
mod method;
mod ops;
mod ops_overloaded;
mod pat;
mod path_args;
mod results;
mod scope;
mod traits;
mod unsafety;
mod wf;

pub use results::{
    Adjustment, AssocValue, AutoBorrow, AutoDeref, BindingMode, CastKind, DerefStep,
    PointerCoercion, TypeckResults,
};

use std::collections::BTreeMap;

use bluing_hir::CrateId;
use bluing_hir::body::{Body, BodyOwner};
use bluing_ty::TyCx;
use bluing_ty::ty::TyKind;

use crate::fn_ctxt::FnCtxt;

/// Checks the items and bodies of the crates in `crates`, reporting errors
/// to `cx.diagnostics`. Dependencies (the standard library) were checked on
/// their own and are trusted, as rustc trusts its precompiled ones.
pub fn typeck(
    cx: &mut TyCx<'_>,
    bodies: &BTreeMap<BodyOwner, Body>,
    crates: &[CrateId],
) -> BTreeMap<BodyOwner, TypeckResults> {
    wf::check_items(cx, crates);
    coherence::check(cx, crates);
    impl_check::check(cx, crates);
    bodies
        .iter()
        .filter(|(owner, _)| crates.contains(&body_crate(cx.hir, **owner)))
        .map(|(&owner, body)| (owner, check_body(cx, body, bodies)))
        .collect()
}

fn body_crate(hir: &bluing_hir::Hir, owner: BodyOwner) -> CrateId {
    match owner {
        BodyOwner::Fn(id) => owner_crate(hir, bluing_hir::GenericOwner::Fn(id)),
        BodyOwner::Const(id) => {
            let module = match hir.consts[id].container {
                bluing_hir::hir::Container::Module(module) => module,
                bluing_hir::hir::Container::Trait(t) => hir.traits[t].module,
                bluing_hir::hir::Container::Impl(i) => hir.impls[i].module,
            };
            hir.modules[module].krate
        }
        BodyOwner::Static(id) => hir.modules[hir.statics[id].module].krate,
    }
}

fn check_body(cx: &mut TyCx<'_>, body: &Body, bodies: &BTreeMap<BodyOwner, Body>) -> TypeckResults {
    let mut fcx = FnCtxt::new(cx, body);
    match body.owner {
        BodyOwner::Fn(id) => {
            let sig = fcx.cx.items.fn_sigs[id];
            fcx.in_unsafe = sig.is_unsafe;
            let all: Vec<_> = fcx.cx.interner.tys(sig.inputs_and_output).to_vec();
            let range = fcx.cx.hir.functions[id].loc.range;
            let all: Vec<_> = all
                .into_iter()
                .map(|ty| {
                    let ty = fcx.erase_regions(ty);
                    fcx.normalize(ty, range)
                })
                .collect();
            let (output, mut inputs) = all
                .split_last()
                .map(|(o, i)| (*o, i.iter().copied()))
                .expect("a signature has a return type");
            if let Some(local) = body.self_local {
                let self_ty = inputs.next().unwrap_or_else(|| fcx.cx.interner.error());
                fcx.results.local_tys.insert(local, self_ty);
            }
            for &pat in &body.params {
                let ty = inputs.next().unwrap_or_else(|| fcx.cx.interner.error());
                // A binding checks the size itself; other patterns still
                // need a sized parameter.
                if !matches!(body.pats[pat], bluing_hir::body::Pat::Bind { .. }) {
                    let range = body.pat_ranges.get(pat).copied().unwrap_or_default();
                    fcx.require_sized(range, ty);
                }
                fcx.check_pat_top(pat, ty);
            }
            if !matches!(fcx.cx.interner.kind(output), TyKind::Never) {
                let range = fcx.cx.hir.functions[id].loc.range;
                fcx.require_sized(range, output);
            }
            fcx.ret_ty = Some(output);
            fcx.check_expr_coercible(body.root, output);
        }
        BodyOwner::Const(id) => {
            let ty = fcx.cx.items.const_tys[id];
            let ty = fcx.erase_regions(ty);
            let range = fcx.cx.hir.consts[id].loc.range;
            let ty = fcx.normalize(ty, range);
            fcx.check_expr_coercible(body.root, ty);
        }
        BodyOwner::Static(id) => {
            let ty = fcx.cx.items.static_tys[id];
            let ty = fcx.erase_regions(ty);
            fcx.check_expr_coercible(body.root, ty);
        }
    }
    fcx.finish();
    fcx.check_matches(bodies);
    fcx.check_const_context();
    fcx.results
}

/// The crate an item with generics is defined in.
pub(crate) fn owner_crate(
    hir: &bluing_hir::Hir,
    owner: bluing_hir::GenericOwner,
) -> bluing_hir::CrateId {
    use bluing_hir::GenericOwner;
    use bluing_hir::hir::Container;
    let container_module = |container: Container| match container {
        Container::Module(module) => module,
        Container::Trait(id) => hir.traits[id].module,
        Container::Impl(id) => hir.impls[id].module,
    };
    let module = match owner {
        GenericOwner::Struct(id) => hir.structs[id].module,
        GenericOwner::Enum(id) => hir.enums[id].module,
        GenericOwner::Fn(id) => container_module(hir.functions[id].container),
        GenericOwner::Trait(id) => hir.traits[id].module,
        GenericOwner::Impl(id) => hir.impls[id].module,
        GenericOwner::TypeAlias(id) => container_module(hir.type_aliases[id].container),
    };
    hir.modules[module].krate
}
