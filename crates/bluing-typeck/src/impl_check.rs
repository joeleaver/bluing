//! Checks of trait impls against their traits: every item the trait has
//! without a default is implemented, no other items are, and each one
//! matches the trait's: functions take the same `self`, parameters and
//! generics, with the same types (after `Self` and the trait's parameters
//! are the impl's) and no stricter bounds; constants have the same type.

use bluing_base::{Code, Diagnostic, FileId, TextRange};
use bluing_hir::hir::AssocItem;
use bluing_hir::{ConstId, FnId, GenericOwner, ImplId, Name};
use bluing_ty::TraitRef;
use bluing_ty::fold::{EraseRegions, TyFolder, subst};
use bluing_ty::generics::{Generics, ParamKind, generics_of};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{GenericArg, ParamIndex, Region, Substs, Ty, TyKind};
use bluing_ty::{ConstEval, TyCx};

use crate::infer::InferCtxt;
use crate::traits::{Fulfillment, Obligation, Solver, instantiate_own_predicates, param_env};

pub fn check(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, crates: &[bluing_hir::CrateId]) {
    let hir = cx.hir;
    let impls: Vec<(ImplId, TraitRef)> = hir
        .impls
        .iter()
        .filter(|(_, imp)| crates.contains(&hir.modules[imp.module].krate))
        .filter_map(|(id, _)| cx.impl_trait_refs.get(id).map(|&trait_ref| (id, trait_ref)))
        .collect();
    for (id, trait_ref) in impls {
        check_impl(cx, consts, id, trait_ref);
    }
}

fn error(cx: &mut TyCx<'_>, file: FileId, range: TextRange, code: Code, message: String) {
    cx.diagnostics
        .push(Diagnostic::new(file, range, code, message));
}

fn item_name(cx: &TyCx<'_>, item: AssocItem) -> Option<Name> {
    match item {
        AssocItem::Fn(id) => Some(cx.hir.functions[id].name.clone()),
        AssocItem::Const(id) => cx.hir.consts[id].name.clone(),
        AssocItem::TypeAlias(id) => Some(cx.hir.type_aliases[id].name.clone()),
    }
}

fn item_loc(cx: &TyCx<'_>, item: AssocItem) -> bluing_hir::hir::Loc {
    match item {
        AssocItem::Fn(id) => cx.hir.functions[id].loc,
        AssocItem::Const(id) => cx.hir.consts[id].loc,
        AssocItem::TypeAlias(id) => cx.hir.type_aliases[id].loc,
    }
}

fn kind_name(item: AssocItem) -> &'static str {
    match item {
        AssocItem::Fn(_) => "method",
        AssocItem::Const(_) => "associated constant",
        AssocItem::TypeAlias(_) => "associated type",
    }
}

fn check_impl(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, id: ImplId, trait_ref: TraitRef) {
    let hir = cx.hir;
    let imp = &hir.impls[id];
    let tr = &hir.traits[trait_ref.trait_id];
    let trait_name = tr.name.clone();
    if imp.is_unsafe != tr.is_unsafe {
        let message = if imp.is_unsafe {
            format!("implementing the trait `{trait_name}` is not unsafe; remove `unsafe`")
        } else {
            format!("the trait `{trait_name}` requires an `unsafe impl` declaration")
        };
        error(cx, imp.loc.file, imp.loc.range, Code::TraitImpl, message);
    }
    let mut implemented = Vec::new();
    for &item in &imp.items {
        let Some(name) = item_name(cx, item) else {
            continue;
        };
        let loc = item_loc(cx, item);
        // The trait item of the same name, preferring one of the same kind.
        let named: Vec<AssocItem> = tr
            .items
            .iter()
            .copied()
            .filter(|&trait_item| item_name(cx, trait_item).as_ref() == Some(&name))
            .collect();
        let in_trait = named
            .iter()
            .copied()
            .find(|&trait_item| kind_name(trait_item) == kind_name(item))
            .or(named.first().copied());
        match (in_trait, item) {
            (None, _) => {
                let message = format!(
                    "{} `{name}` is not a member of trait `{trait_name}`",
                    kind_name(item)
                );
                error(cx, loc.file, loc.range, Code::TraitImpl, message);
            }
            (Some(AssocItem::Fn(trait_fn)), AssocItem::Fn(impl_fn)) => {
                implemented.push(AssocItem::Fn(trait_fn));
                compare_fn(cx, consts, id, trait_ref, trait_fn, impl_fn);
            }
            (Some(AssocItem::Const(trait_const)), AssocItem::Const(impl_const)) => {
                implemented.push(AssocItem::Const(trait_const));
                compare_const(cx, consts, id, trait_ref, trait_const, impl_const);
            }
            (Some(trait_item @ AssocItem::TypeAlias(_)), AssocItem::TypeAlias(_)) => {
                implemented.push(trait_item);
            }
            (Some(trait_item), _) => {
                implemented.push(trait_item);
                let message = format!(
                    "item `{name}` is {} {}, which does not match its trait `{trait_name}`",
                    if matches!(item, AssocItem::Const(_)) {
                        "an"
                    } else {
                        "a"
                    },
                    kind_name(item)
                );
                error(cx, loc.file, loc.range, Code::TraitImpl, message);
            }
        }
    }
    // A trait item is implemented by an impl item of its name and kind
    // (several trait items of one name were reported as duplicates).
    let is_implemented = |cx: &TyCx<'_>, item: AssocItem| {
        implemented.iter().any(|&done| {
            kind_name(done) == kind_name(item) && item_name(cx, done) == item_name(cx, item)
        })
    };
    let missing: Vec<String> = tr
        .items
        .iter()
        .copied()
        .filter(|item| !is_implemented(cx, *item) && !has_default(cx, *item))
        .filter_map(|item| item_name(cx, item))
        .map(|name| format!("`{name}`"))
        .collect();
    if !missing.is_empty() {
        let message = format!(
            "not all trait items implemented, missing: {}",
            missing.join(", ")
        );
        error(cx, imp.loc.file, imp.loc.range, Code::TraitImpl, message);
    }
}

fn has_default(cx: &TyCx<'_>, item: AssocItem) -> bool {
    match item {
        AssocItem::Fn(id) => cx.hir.functions[id].body.is_some(),
        AssocItem::Const(id) => cx.hir.consts[id].body.is_some(),
        // Defaults of associated types are unstable.
        AssocItem::TypeAlias(_) => false,
    }
}

/// The arguments that turn the trait method's generics into the impl
/// method's: the impl's trait reference for the trait's parameters, then
/// the impl method's own parameters in order. `None` if their numbers or
/// kinds differ (reported).
fn trait_to_impl_substs(
    cx: &mut TyCx<'_>,
    trait_ref: TraitRef,
    trait_fn: FnId,
    impl_fn: FnId,
) -> Option<Substs> {
    let trait_generics = generics_of(cx.hir, GenericOwner::Fn(trait_fn));
    let impl_generics = generics_of(cx.hir, GenericOwner::Fn(impl_fn));
    let count = |generics: &Generics, wanted: fn(ParamKind) -> bool| {
        generics
            .own()
            .iter()
            .filter(|param| wanted(param.kind))
            .count()
    };
    let is_type = |kind| matches!(kind, ParamKind::Type { .. });
    let is_const = |kind| matches!(kind, ParamKind::Const { .. });
    let f = &cx.hir.functions[impl_fn];
    for (what, wanted) in [
        ("type", is_type as fn(ParamKind) -> bool),
        ("const", is_const),
    ] {
        let (expected, found) = (
            count(&trait_generics, wanted),
            count(&impl_generics, wanted),
        );
        if expected != found {
            let message = format!(
                "method `{}` has {found} {what} parameter{} but its trait declaration has {expected}",
                f.name,
                if found == 1 { "" } else { "s" }
            );
            error(cx, f.loc.file, f.loc.range, Code::TraitImpl, message);
            return None;
        }
    }
    let mut args: Vec<GenericArg> = cx.interner.args(trait_ref.substs).to_vec();
    let impl_own: Vec<(usize, ParamKind)> = impl_generics
        .own()
        .iter()
        .enumerate()
        .map(|(index, param)| (impl_generics.own_start as usize + index, param.kind))
        .collect();
    let mut lifetimes = impl_own
        .iter()
        .filter(|(_, kind)| *kind == ParamKind::Lifetime);
    let mut types = impl_own.iter().filter(|(_, kind)| is_type(*kind));
    let mut consts = impl_own.iter().filter(|(_, kind)| is_const(*kind));
    for param in trait_generics.own() {
        let arg = match param.kind {
            ParamKind::Lifetime => match lifetimes.next() {
                Some(&(index, _)) => GenericArg::Region(Region::Param(ParamIndex(index as u32))),
                None => GenericArg::Region(Region::Erased),
            },
            ParamKind::Type { .. } => {
                let &(index, _) = types.next().expect("counts are equal");
                GenericArg::Ty(cx.interner.intern(TyKind::Param(ParamIndex(index as u32))))
            }
            ParamKind::Const { .. } => {
                let &(index, _) = consts.next().expect("counts are equal");
                GenericArg::Const(bluing_ty::ty::Const::Param(ParamIndex(index as u32)))
            }
        };
        args.push(arg);
    }
    Some(cx.interner.substs(args))
}

fn compare_fn(
    cx: &mut TyCx<'_>,
    consts: &mut dyn ConstEval,
    id: ImplId,
    trait_ref: TraitRef,
    trait_fn: FnId,
    impl_fn: FnId,
) {
    let hir = cx.hir;
    let (t, f) = (&hir.functions[trait_fn], &hir.functions[impl_fn]);
    let (file, range, name) = (f.loc.file, f.loc.range, f.name.clone());
    match (t.self_param.is_some(), f.self_param.is_some()) {
        (true, false) => {
            let message = format!(
                "method `{name}` has a `self` declaration in the trait, but not in the impl"
            );
            error(cx, file, range, Code::TraitImpl, message);
            return;
        }
        (false, true) => {
            let message = format!(
                "method `{name}` has a `self` declaration in the impl, but not in the trait"
            );
            error(cx, file, range, Code::TraitImpl, message);
            return;
        }
        _ => {}
    }
    if t.params.len() != f.params.len() {
        let message = format!(
            "method `{name}` has {} parameter{} but the declaration in trait `{}` has {}",
            f.params.len() + usize::from(f.self_param.is_some()),
            if f.params.len() + usize::from(f.self_param.is_some()) == 1 {
                ""
            } else {
                "s"
            },
            hir.traits[trait_ref.trait_id].name,
            t.params.len() + usize::from(t.self_param.is_some()),
        );
        error(cx, file, range, Code::TraitImpl, message);
        return;
    }
    let Some(substs) = trait_to_impl_substs(cx, trait_ref, trait_fn, impl_fn) else {
        return;
    };
    if !crate::impl_regions::check_region_bounds_on_impl_fn(cx, trait_fn, impl_fn) {
        return;
    }
    let trait_sig = cx.items.fn_sigs[trait_fn];
    let impl_sig = cx.items.fn_sigs[impl_fn];
    let expected: Vec<Ty> = cx
        .interner
        .tys(trait_sig.inputs_and_output)
        .to_vec()
        .into_iter()
        .map(|ty| subst(&mut cx.interner, ty, substs))
        .collect();
    let found: Vec<Ty> = cx.interner.tys(impl_sig.inputs_and_output).to_vec();
    let owner = GenericOwner::Fn(impl_fn);
    let mut env = param_env(cx, owner);
    let generics = generics_of(cx.hir, owner);
    let mut infer = InferCtxt::default();
    let crate_id = cx.hir.modules[cx.hir.impls[id].module].krate;
    let mut types_match = trait_sig.is_unsafe == impl_sig.is_unsafe;
    for (&expected, &found) in expected.iter().zip(&found) {
        let mut solver = Solver {
            cx,
            consts,
            infer: &mut infer,
            param_env: &env,
            generics: &generics,
            crate_id,
            intercrate: false,
        };
        let expected_erased = EraseRegions::new(&mut solver.cx.interner).fold_ty(expected);
        let found_erased = EraseRegions::new(&mut solver.cx.interner).fold_ty(found);
        let (expected_erased, _) = solver.normalize(expected_erased, 0);
        let (found_erased, _) = solver.normalize(found_erased, 0);
        types_match &= solver
            .infer
            .unify(&mut solver.cx.interner, expected_erased, found_erased)
            .is_ok();
    }
    if !types_match {
        let message = format!("method `{name}` has an incompatible type for trait");
        error(cx, file, range, Code::TraitImpl, message);
        return;
    }
    // Lifetimes must correspond one to one; anything else (an impl more
    // general than its trait) needs region checking.
    let mut pairs = Vec::new();
    for (&expected, &found) in expected.iter().zip(&found) {
        if !region_pairs(cx, expected, found, &mut pairs) {
            pairs.clear();
            break;
        }
    }
    if !is_bijection(&pairs) {
        let message = format!(
            "comparing the lifetimes of method `{name}` with its trait's is not supported yet: write them as the trait does"
        );
        error(cx, file, range, Code::NotYetSupported, message);
    }
    // The impl method may not require more than the trait method.
    let trait_env: Vec<Predicate> = {
        let own = instantiate_own_predicates(cx, GenericOwner::Fn(trait_fn), substs);
        let impl_env = param_env(cx, GenericOwner::Impl(id));
        let mut all: Vec<Predicate> = own.into_iter().map(|(predicate, _)| predicate).collect();
        all.extend(impl_env);
        cx.elaborate(all)
            .into_iter()
            .map(|predicate| predicate.erase_regions(cx))
            .collect()
    };
    env = trait_env;
    let identity = cx.identity_substs(owner);
    let required: Vec<(Predicate, TextRange)> = instantiate_own_predicates(cx, owner, identity);
    let mut fulfillment = Fulfillment::default();
    let reported = cx.diagnostics.len();
    for (predicate, _) in &required {
        fulfillment.register(Obligation {
            predicate: *predicate,
            file,
            range,
            depth: 0,
        });
    }
    let mut solver = Solver {
        cx,
        consts,
        infer: &mut infer,
        param_env: &env,
        generics: &generics,
        crate_id,
        intercrate: false,
    };
    fulfillment.select_where_possible(&mut solver);
    let stricter =
        solver.cx.diagnostics.len() > reported || !fulfillment.take_pending(&mut solver).is_empty();
    cx.diagnostics.truncate(reported);
    if stricter {
        let message = format!(
            "impl has stricter requirements than trait: method `{name}` has bounds its trait's declaration does not"
        );
        error(cx, file, range, Code::TraitImpl, message);
    }
}

/// Collects the corresponding lifetimes of two types of the same shape;
/// `false` if their shapes differ (an associated type on one side).
pub(crate) fn region_pairs(cx: &TyCx<'_>, a: Ty, b: Ty, pairs: &mut Vec<(Region, Region)>) -> bool {
    let (ka, kb) = (cx.interner.kind(a), cx.interner.kind(b));
    match (ka, kb) {
        (TyKind::Ref(ra, a, _), TyKind::Ref(rb, b, _)) => {
            pairs.push((*ra, *rb));
            region_pairs(cx, *a, *b, pairs)
        }
        (TyKind::Adt(_, xs), TyKind::Adt(_, ys)) | (TyKind::FnDef(_, xs), TyKind::FnDef(_, ys)) => {
            let (xs, ys) = (cx.interner.args(*xs), cx.interner.args(*ys));
            xs.iter().zip(ys).all(|(x, y)| match (x, y) {
                (GenericArg::Ty(x), GenericArg::Ty(y)) => region_pairs(cx, *x, *y, pairs),
                (GenericArg::Region(x), GenericArg::Region(y)) => {
                    pairs.push((*x, *y));
                    true
                }
                _ => true,
            })
        }
        (TyKind::Tuple(xs), TyKind::Tuple(ys)) => {
            let (xs, ys) = (cx.interner.tys(*xs), cx.interner.tys(*ys));
            xs.iter()
                .zip(ys)
                .all(|(x, y)| region_pairs(cx, *x, *y, pairs))
        }
        (TyKind::RawPtr(a, _), TyKind::RawPtr(b, _))
        | (TyKind::Slice(a), TyKind::Slice(b))
        | (TyKind::Array(a, _), TyKind::Array(b, _)) => region_pairs(cx, *a, *b, pairs),
        (TyKind::FnPtr(x), TyKind::FnPtr(y)) => {
            let (xs, ys) = (
                cx.interner.tys(x.inputs_and_output),
                cx.interner.tys(y.inputs_and_output),
            );
            xs.iter()
                .zip(ys)
                .all(|(x, y)| region_pairs(cx, *x, *y, pairs))
        }
        (TyKind::Alias(_), _) | (_, TyKind::Alias(_)) => ka == kb,
        _ => true,
    }
}

/// Whether each lifetime on one side corresponds to exactly one on the
/// other, and `'static` to `'static`.
fn is_bijection(pairs: &[(Region, Region)]) -> bool {
    pairs.iter().all(|&(a, b)| {
        (a == Region::Static) == (b == Region::Static)
            && pairs.iter().all(|&(c, d)| (a == c) == (b == d))
    })
}

fn compare_const(
    cx: &mut TyCx<'_>,
    consts: &mut dyn ConstEval,
    id: ImplId,
    trait_ref: TraitRef,
    trait_const: ConstId,
    impl_const: ConstId,
) {
    let c = &cx.hir.consts[impl_const];
    let (file, range) = (c.loc.file, c.loc.range);
    let name = c.name.clone().unwrap_or_else(|| Name::new("_"));
    let expected = cx.items.const_tys[trait_const];
    let expected = subst(&mut cx.interner, expected, trait_ref.substs);
    let found = cx.items.const_tys[impl_const];
    let env = param_env(cx, GenericOwner::Impl(id));
    let generics = generics_of(cx.hir, GenericOwner::Impl(id));
    let mut infer = InferCtxt::default();
    let crate_id = cx.hir.modules[cx.hir.impls[id].module].krate;
    let mut solver = Solver {
        cx,
        consts,
        infer: &mut infer,
        param_env: &env,
        generics: &generics,
        crate_id,
        intercrate: false,
    };
    let expected = EraseRegions::new(&mut solver.cx.interner).fold_ty(expected);
    let found = EraseRegions::new(&mut solver.cx.interner).fold_ty(found);
    let (expected, _) = solver.normalize(expected, 0);
    let (found, _) = solver.normalize(found, 0);
    if solver
        .infer
        .unify(&mut solver.cx.interner, expected, found)
        .is_err()
    {
        let message = format!("associated constant `{name}` has an incompatible type for trait");
        error(cx, file, range, Code::TraitImpl, message);
    }
}
