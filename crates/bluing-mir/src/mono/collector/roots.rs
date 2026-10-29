//! The collector's roots, as rustc's `RootCollector`.

use bluing_hir::effective_vis::VisDef;
use bluing_hir::hir::{AssocItem, ModuleItem};
use bluing_hir::{CrateId, DefId, GenericOwner};
use bluing_ty::ty::CallableId;

use super::MonoItem;
use crate::interpret::Evaluator;
use crate::mono::Reachability;
use crate::mono::instance::Instance;
use crate::mono::reachable::requires_monomorphization;

/// The roots of `krate`, as rustc's `RootCollector` with the lazy
/// strategy for a library: every static, and each function and impl
/// method that is not generic and is exported compiled.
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
    items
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
