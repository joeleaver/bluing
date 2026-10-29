//! Type inference and checking of bodies.
//!
//! [`check_items`] checks items, and [`check_body`] checks a function body,
//! constant initializer or anonymous constant against the signatures
//! `bluing-ty` collected, recording the type of every expression, pattern
//! and local. Normalizing types evaluates the anonymous constants in them,
//! through a [`bluing_ty::ConstEval`] (constant evaluation, which
//! `bluing-mir` implements, and which may check other bodies to do it).
//! What is covered is listed in DESIGN.md; anything beyond it is reported as
//! not supported yet.

mod adt;
mod args;
mod assoc;
mod assoc_trait;
mod autoderef;
mod body_env;
mod call;
mod cast;
mod coerce;
mod coherence;
mod const_check;
mod control;
mod entry;
mod enums;
mod expr;
mod facts;
mod finish;
mod fn_ctxt;
mod impl_check;
mod impl_regions;
mod infer;
mod late_lints;
mod layout;
mod leak_check;
mod matching;
mod method;
mod ops;
mod ops_overloaded;
mod pat;
mod path_args;
mod relate;
mod repr;
mod results;
mod scope;
mod traits;
mod unsafety;
mod wf;

pub use body_env::BodyEnv;
pub use facts::{adt_field_owners, body_context, container_module, field_count};
pub use infer::visit as visit_ty;
pub use results::{
    Adjustment, AssocValue, AutoBorrow, AutoDeref, BindingMode, CastKind, DerefStep,
    PointerCoercion, Safety, TypeckResults,
};
pub use traits::{FnResolution, lang_predicate};

use bluing_hir::CrateId;
use bluing_hir::body::{Body, BodyOwner};
use bluing_ty::ty::TyKind;
use bluing_ty::{ConstEval, TyCx};

use crate::coerce::CoerceMany;
use crate::fn_ctxt::FnCtxt;

/// Checks the items of the crates in `crates`: their well-formedness,
/// enums' discriminants, representations, coherence, and impls against
/// their traits. Errors go
/// to `cx.diagnostics`. Dependencies (the standard library) were checked on
/// their own and are trusted, as rustc trusts its precompiled ones.
pub fn check_items(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, crates: &[CrateId]) {
    wf::check_items(cx, consts, crates);
    enums::check(cx, consts, crates);
    repr::check(cx, consts, crates);
    coherence::check(cx, consts, crates);
    impl_check::check(cx, consts, crates);
    entry::check(cx, consts, crates);
}

/// The crate `owner`'s body is in.
pub fn body_crate(cx: &TyCx<'_>, owner: BodyOwner) -> CrateId {
    let (module, _) = facts::body_context(cx, owner);
    cx.hir.modules[module].krate
}

/// Type checks `body`, reporting errors to `cx.diagnostics`. Evaluating the
/// constants in its types may type check other bodies, through `consts`.
pub fn check_body(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, body: &Body) -> TypeckResults {
    let mut fcx = FnCtxt::new(cx, consts, body);
    match body.owner {
        BodyOwner::Fn(id) => {
            // The signature's late-bound and elided lifetimes are free in
            // the body.
            let sig = fcx.cx.items.fn_sigs[id];
            let sig = bluing_ty::binder::liberate_sig(&mut fcx.cx.interner, sig);
            fcx.in_unsafe = sig.is_unsafe;
            let all: Vec<_> = fcx.cx.interner.tys(sig.inputs_and_output).to_vec();
            let range = fcx.cx.hir.functions[id].loc.range;
            let all: Vec<_> = all.into_iter().map(|ty| fcx.normalize(ty, range)).collect();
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
            fcx.ret_coercion = Some(CoerceMany::new(&mut fcx, Some(output)));
            fcx.check_return_or_body_tail(body.root);
        }
        BodyOwner::Const(id) => {
            let ty = fcx.cx.items.const_tys[id];
            let range = fcx.cx.hir.consts[id].loc.range;
            let ty = fcx.normalize(ty, range);
            fcx.check_expr_coercible(body.root, ty);
        }
        BodyOwner::Static(id) => {
            let ty = fcx.cx.items.static_tys[id];
            fcx.check_expr_coercible(body.root, ty);
        }
        // Of the type lowering it decided, or none if that failed.
        BodyOwner::AnonConst(id) => {
            let ty = match fcx.cx.anon_const_tys.get(&id) {
                Some(&ty) => ty,
                None => fcx.cx.interner.error(),
            };
            fcx.check_expr_coercible(body.root, ty);
        }
    }
    fcx.finish();
    fcx.check_range_pats();
    fcx.check_const_context();
    fcx.check_late_lints();
    fcx.results.tainted_by_errors = fcx.has_errors();
    fcx.results
}

/// The crate an item with generics is defined in.
pub(crate) fn owner_crate(
    hir: &bluing_hir::Hir,
    owner: bluing_hir::GenericOwner,
) -> bluing_hir::CrateId {
    use bluing_hir::GenericOwner;
    let container_module = |container| facts::container_module(hir, container);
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
