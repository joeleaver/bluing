//! The collector's roots, as rustc's `RootCollector`.

use bluing_hir::effective_vis::VisDef;
use bluing_hir::hir::{AssocItem, ModuleItem};
use bluing_hir::{CrateId, DefId, GenericOwner, Name};
use bluing_ty::ty::{CallableId, GenericArg};

use super::MonoItem;
use crate::interpret::Evaluator;
use crate::mono::Reachability;
use crate::mono::instance::{self, Instance};
use crate::mono::reachable::requires_monomorphization;

/// The roots of `krate`, as rustc's `RootCollector` with the lazy
/// strategy: every static, and each function and impl method that is not
/// generic and is exported compiled; for an executable, its `main` and
/// the runtime's `lang_start` for it (`push_extra_entry_roots`).
pub(super) fn roots(
    ev: &mut Evaluator<'_, '_>,
    krate: CrateId,
    reachability: &Reachability,
) -> Vec<MonoItem> {
    let hir = ev.cx.hir;
    let mut items = Vec::new();
    let mut impls = Vec::new();
    let mut modules = vec![ev.cx.resolutions.crate_roots[krate]];
    while let Some(module) = modules.pop() {
        for &item in &hir.modules[module].items {
            match item {
                ModuleItem::Module(child) => modules.push(child),
                ModuleItem::Static(id) => items.push(MonoItem::Static(id)),
                ModuleItem::Fn(id) => items.extend(root_fn(ev, reachability, id)),
                ModuleItem::Impl(id) => impls.push(id),
                _ => {}
            }
        }
    }
    for id in impls {
        for &item in &hir.impls[id].items {
            if let AssocItem::Fn(f) = item {
                items.extend(root_fn(ev, reachability, f));
            }
        }
    }
    if let Some(entry) = entry(ev, krate) {
        items.push(MonoItem::Fn(entry.main));
        items.push(MonoItem::Fn(entry.start));
    }
    items
}

/// An executable's entry: its `main`, and `std`'s `lang_start` for
/// `main`'s return type, which runs it.
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    pub main: Instance,
    pub start: Instance,
}

/// The entry of `krate`, if it is an executable (rustc's `entry_fn` and
/// the instances `push_extra_entry_roots` makes of it).
pub fn entry(ev: &mut Evaluator<'_, '_>, krate: CrateId) -> Option<Entry> {
    let &main_id = ev.cx.resolutions.entry_fns.get(krate)?;
    let substs = ev.cx.interner.substs(Vec::new());
    let main = Instance::mono(CallableId::Fn(main_id), substs);
    let Some(&DefId::Fn(start_id)) = ev.cx.hir.lang_items.get(&Name::new("start")) else {
        unreachable!("`std` has the `start` lang item")
    };
    // `main` has no parameters, so its return type has no late-bound
    // regions; normalized, with lifetimes erased.
    let sig = ev.cx.items.fn_sigs[main_id];
    let output = *ev
        .cx
        .interner
        .tys(sig.inputs_and_output)
        .last()
        .expect("a return type");
    let output = instance::monomorphize(ev, output, substs);
    let start_substs = ev.cx.interner.substs(vec![GenericArg::Ty(output)]);
    let Ok(start) = instance::resolve(ev, CallableId::Fn(start_id), start_substs) else {
        unreachable!("`lang_start` resolves to itself")
    };
    Some(Entry { main, start })
}

fn root_fn(
    ev: &mut Evaluator<'_, '_>,
    reachability: &Reachability,
    id: bluing_hir::FnId,
) -> Option<MonoItem> {
    // Functions of `extern` blocks are foreign items, which rustc's root
    // collector does not visit.
    let is_root = ev.cx.hir.functions[id].foreign.is_none()
        && !requires_monomorphization(ev.cx, GenericOwner::Fn(id))
        && reachability.is_reachable_non_generic(ev.cx, VisDef::Def(DefId::Fn(id)));
    // rustc's `Instance::mono`: the identity arguments, lifetimes erased
    // (a function needing no monomorphization has only lifetime
    // parameters, its impl's among them).
    is_root.then(|| {
        let env = bluing_typeck::BodyEnv::new(ev.cx, bluing_hir::BodyOwner::Fn(id));
        let substs = env.identity_substs(ev.cx);
        MonoItem::Fn(Instance::mono(CallableId::Fn(id), substs))
    })
}
