//! Coherence: each trait reference has at most one impl, crates only write
//! the impls the orphan rules give them, `Sized` is never implemented, and
//! `Copy` only for types whose fields are all `Copy`. Inherent impls of
//! overlapping types may not define the same name twice.

use bluing_base::{Code, Diagnostic};
use bluing_hir::hir::{AssocItem, Fields};
use bluing_hir::resolve::FieldOwner;
use bluing_hir::{GenericOwner, ImplId, Name};
use bluing_ty::TraitRef;
use bluing_ty::fold::{EraseRegions, TyFolder, fold_substs, subst, subst_substs};
use bluing_ty::generics::{Generics, generics_of};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{AdtId, Mutability, Ty, TyKind};
use bluing_ty::{ConstEval, TyCx};

use crate::infer::InferCtxt;
use crate::traits::orphan::{InCrate, OrphanError};
use crate::traits::{
    Fulfillment, Obligation, Solver, fresh_substs, instantiate_predicates, lang_predicate,
    param_env,
};

pub fn check(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, crates: &[bluing_hir::CrateId]) {
    let hir = cx.hir;
    let checked = |id: ImplId| crates.contains(&hir.modules[hir.impls[id].module].krate);
    let impls: Vec<ImplId> = hir
        .impls
        .iter()
        .map(|(id, _)| id)
        .filter(|&id| checked(id))
        .collect();
    for &id in &impls {
        if let Some(trait_ref) = cx.impl_trait_refs.get(id).copied() {
            check_orphan(cx, consts, id, trait_ref);
            check_lang_impl(cx, consts, id, trait_ref);
        }
    }
    let by_trait: Vec<Vec<ImplId>> = cx.trait_impls.values().cloned().collect();
    for impls in by_trait {
        for (index, &a) in impls.iter().enumerate() {
            for &b in &impls[index + 1..] {
                if !checked(a) && !checked(b) {
                    continue;
                }
                let (ref_a, ref_b) = (cx.impl_trait_refs[a], cx.impl_trait_refs[b]);
                if !cx.args_may_unify(ref_a.substs, ref_b.substs) {
                    continue;
                }
                if let Some(self_ty) = overlap(cx, consts, a, b) {
                    let message = format!(
                        "conflicting implementations of trait `{}` for type `{}`",
                        hir.traits[ref_a.trait_id].name,
                        cx.display(self_ty, None)
                    );
                    error(cx, b, Code::Coherence, message);
                }
            }
        }
    }
    let inherent: Vec<Vec<ImplId>> = cx.inherent_impls.values().cloned().collect();
    for impls in inherent {
        for (index, &a) in impls.iter().enumerate() {
            for &b in &impls[index + 1..] {
                if checked(a) || checked(b) {
                    check_inherent_pair(cx, consts, a, b);
                }
            }
        }
    }
}

fn error(cx: &mut TyCx<'_>, id: ImplId, code: Code, message: String) {
    let loc = cx.hir.impls[id].loc;
    cx.diagnostics
        .push(Diagnostic::new(loc.file, loc.range, code, message));
}

fn solver<'s, 'a>(
    cx: &'s mut TyCx<'a>,
    consts: &'s mut dyn ConstEval,
    infer: &'s mut InferCtxt,
    param_env: &'s [Predicate],
    generics: &'s Generics,
    id: ImplId,
    intercrate: bool,
) -> Solver<'s, 'a> {
    let crate_id = cx.hir.modules[cx.hir.impls[id].module].krate;
    Solver {
        cx,
        consts,
        infer,
        param_env,
        generics,
        crate_id,
        intercrate,
    }
}

/// The orphan rules: a crate implements a trait of another crate only for
/// a trait reference with a local type, and no uncovered type parameter
/// before it.
fn check_orphan(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, id: ImplId, trait_ref: TraitRef) {
    let hir = cx.hir;
    let krate = hir.modules[hir.impls[id].module].krate;
    if hir.modules[hir.traits[trait_ref.trait_id].module].krate == krate {
        return;
    }
    let mut infer = InferCtxt::default();
    let generics = generics_of(hir, GenericOwner::Impl(id));
    let result = solver(cx, consts, &mut infer, &[], &generics, id, false)
        .orphan_check(trait_ref, InCrate::Local(krate));
    match result {
        Ok(()) => {}
        Err(OrphanError::NonLocalInputType) => {
            let message = "only traits defined in the current crate can be implemented for types defined outside of the crate";
            error(cx, id, Code::Coherence, message.to_owned());
        }
        Err(OrphanError::UncoveredTy(ty)) => {
            let message = format!(
                "type parameter `{}` must be covered by another type when it appears before the first local type",
                cx.display(ty, Some(&generics))
            );
            error(cx, id, Code::Coherence, message);
        }
    }
}

/// `Sized` has only the compiler's impls; `Copy` needs every field to be
/// `Copy`, and is only for structs, enums and the primitive and pointer
/// types that are always copied.
fn check_lang_impl(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, id: ImplId, trait_ref: TraitRef) {
    if Some(trait_ref.trait_id) == cx.lang_trait("sized") {
        let message = "explicit impls for the `Sized` trait are not permitted";
        error(cx, id, Code::Coherence, message.to_owned());
        return;
    }
    if Some(trait_ref.trait_id) != cx.lang_trait("copy") {
        return;
    }
    let self_ty = cx.impl_self_ty(id);
    let self_ty = EraseRegions::new(&mut cx.interner).fold_ty(self_ty);
    let (adt, substs) = match *cx.interner.kind(self_ty) {
        TyKind::Adt(adt, substs) => (adt, substs),
        TyKind::Bool
        | TyKind::Char
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Never
        | TyKind::RawPtr(..)
        | TyKind::Ref(_, _, Mutability::Not)
        | TyKind::Error => return,
        _ => {
            let message = "the trait `Copy` cannot be implemented for this type";
            error(cx, id, Code::Coherence, message.to_owned());
            return;
        }
    };
    let owners: Vec<FieldOwner> = match adt {
        AdtId::Struct(s) => vec![FieldOwner::Struct(s)],
        AdtId::Enum(e) => cx.hir.enums[e]
            .variants
            .iter()
            .map(|&variant| FieldOwner::Variant(variant))
            .collect(),
    };
    let env = param_env(cx, GenericOwner::Impl(id));
    let generics = generics_of(cx.hir, GenericOwner::Impl(id));
    let mut infer = InferCtxt::default();
    let mut not_copy = Vec::new();
    for owner in owners {
        let names: Vec<Name> = match match owner {
            FieldOwner::Struct(s) => &cx.hir.structs[s].fields,
            FieldOwner::Variant(v) => &cx.hir.variants[v].fields,
        } {
            Fields::Record(fields) | Fields::Tuple(fields) => {
                fields.iter().map(|field| field.name.clone()).collect()
            }
            Fields::Unit => Vec::new(),
        };
        for (index, field) in cx.items.fields[&owner].clone().into_iter().enumerate() {
            let field = subst(&mut cx.interner, field, substs);
            let field = EraseRegions::new(&mut cx.interner).fold_ty(field);
            let Some(predicate) = lang_predicate(cx, field, "copy") else {
                return;
            };
            let mut solver = solver(cx, consts, &mut infer, &env, &generics, id, false);
            let (field, _) = solver.normalize(field, 0);
            let predicate = match predicate {
                Predicate::Trait(trait_ref) => {
                    let substs = solver
                        .cx
                        .interner
                        .substs(vec![bluing_ty::ty::GenericArg::Ty(field)]);
                    Predicate::Trait(TraitRef {
                        trait_id: trait_ref.trait_id,
                        substs,
                    })
                }
                other => other,
            };
            if !holds(&mut solver, predicate) {
                not_copy.push(format!("`{}`", names[index]));
            }
        }
    }
    if !not_copy.is_empty() {
        let message = format!(
            "the trait `Copy` cannot be implemented for this type: field {} does not implement `Copy`",
            not_copy.join(", ")
        );
        error(cx, id, Code::TraitBound, message);
    }
}

/// Whether `predicate` holds, proving everything it needs.
fn holds(solver: &mut Solver<'_, '_>, predicate: Predicate) -> bool {
    let reported = solver.cx.diagnostics.len();
    let mut fulfillment = Fulfillment::default();
    fulfillment.register(Obligation {
        predicate,
        file: bluing_base::FileId(0),
        range: Default::default(),
        depth: 0,
    });
    fulfillment.select_where_possible(solver);
    let failed = solver.cx.diagnostics.len() > reported;
    solver.cx.diagnostics.truncate(reported);
    !failed && fulfillment.take_pending(solver).is_empty()
}

/// Whether impls `a` and `b` could apply to the same types: the type they
/// overlap on, if so.
fn overlap(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, a: ImplId, b: ImplId) -> Option<Ty> {
    let mut infer = InferCtxt::default();
    let substs_a = fresh_substs(cx, &mut infer, GenericOwner::Impl(a));
    let substs_b = fresh_substs(cx, &mut infer, GenericOwner::Impl(b));
    let self_a = impl_header(cx, a, substs_a);
    let self_b = impl_header(cx, b, substs_b);
    match (self_a, self_b) {
        (Header::Trait(ref_a), Header::Trait(ref_b)) => {
            infer
                .unify_args(&mut cx.interner, ref_a.substs, ref_b.substs)
                .ok()?;
        }
        (Header::Inherent(ty_a), Header::Inherent(ty_b)) => {
            infer.unify(&mut cx.interner, ty_a, ty_b).ok()?;
        }
        _ => return None,
    }
    let mut predicates: Vec<Predicate> =
        instantiate_predicates(cx, GenericOwner::Impl(a), substs_a)
            .into_iter()
            .map(|(predicate, _)| predicate)
            .collect();
    predicates.extend(
        instantiate_predicates(cx, GenericOwner::Impl(b), substs_b)
            .into_iter()
            .map(|(predicate, _)| predicate),
    );
    let generics = Generics::default();
    let mut solver = solver(cx, consts, &mut infer, &[], &generics, b, true);
    for predicate in predicates {
        if !solver.may_hold(predicate) {
            return None;
        }
    }
    let self_ty = solver.cx.impl_self_ty(b);
    let self_ty = subst(&mut solver.cx.interner, self_ty, substs_b);
    let self_ty = EraseRegions::new(&mut solver.cx.interner).fold_ty(self_ty);
    let self_ty = solver.infer.resolve(&mut solver.cx.interner, self_ty);
    // An impl whose types have errors was reported already.
    (!crate::traits::references_error(solver.cx, self_ty)).then_some(self_ty)
}

enum Header {
    Trait(TraitRef),
    Inherent(Ty),
}

fn impl_header(cx: &mut TyCx<'_>, id: ImplId, substs: bluing_ty::ty::Substs) -> Header {
    match cx.impl_trait_refs.get(id).copied() {
        Some(trait_ref) => {
            let impl_substs = subst_substs(&mut cx.interner, trait_ref.substs, substs);
            let impl_substs = fold_substs(&mut EraseRegions::new(&mut cx.interner), impl_substs);
            Header::Trait(TraitRef {
                trait_id: trait_ref.trait_id,
                substs: impl_substs,
            })
        }
        None => {
            let self_ty = cx.impl_self_ty(id);
            let self_ty = subst(&mut cx.interner, self_ty, substs);
            Header::Inherent(EraseRegions::new(&mut cx.interner).fold_ty(self_ty))
        }
    }
}

/// Two inherent impls that could apply to the same type may not define the
/// same function or constant.
fn check_inherent_pair(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, a: ImplId, b: ImplId) {
    let hir = cx.hir;
    let names_a: Vec<Name> = hir.impls[a]
        .items
        .iter()
        .filter_map(|&item| item_name(cx, item))
        .collect();
    let duplicates: Vec<(Name, bluing_hir::hir::Loc)> = hir.impls[b]
        .items
        .iter()
        .filter_map(|&item| {
            let name = item_name(cx, item)?;
            names_a.contains(&name).then(|| (name, item_loc(cx, item)))
        })
        .collect();
    if duplicates.is_empty() || overlap(cx, consts, a, b).is_none() {
        return;
    }
    for (name, loc) in duplicates {
        let message = format!("duplicate definitions with name `{name}`");
        cx.diagnostics.push(Diagnostic::new(
            loc.file,
            loc.range,
            Code::Duplicate,
            message,
        ));
    }
}

fn item_name(cx: &TyCx<'_>, item: AssocItem) -> Option<Name> {
    match item {
        AssocItem::Fn(id) => Some(cx.hir.functions[id].name.clone()),
        AssocItem::Const(id) => cx.hir.consts[id].name.clone(),
        AssocItem::TypeAlias(_) => None,
    }
}

fn item_loc(cx: &TyCx<'_>, item: AssocItem) -> bluing_hir::hir::Loc {
    match item {
        AssocItem::Fn(id) => cx.hir.functions[id].loc,
        AssocItem::Const(id) => cx.hir.consts[id].loc,
        AssocItem::TypeAlias(id) => cx.hir.type_aliases[id].loc,
    }
}
