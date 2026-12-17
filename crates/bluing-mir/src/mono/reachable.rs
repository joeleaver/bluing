//! The items a library makes available to other crates, as rustc's
//! `rustc_passes/src/reachable.rs` finds them: whatever other crates can
//! reach (by effective visibility), and what the code they may compile
//! themselves mentions: the bodies of generic, `#[inline]` and `const`
//! functions, the values of constants and statics. Reachability stops at
//! a function compiled in this crate, which the collector starts from.
//! A library (`any_library`) keeps everything it reaches; an executable
//! only items with `#[no_mangle]` or `#[export_name]`, which scripts
//! cannot write, so nothing (its bodies are still scanned, as rustc's).

use std::collections::BTreeSet;

use bluing_hir::body::{Expr, ExprId, PathExpr};
use bluing_hir::effective_vis::{CtorOf, EffectiveVisibilities, Level, VisDef};
use bluing_hir::hir::{AssocItem, Container, InlineAttr, ModuleItem};
use bluing_hir::resolve::{Res, ScopeOrigin};
use bluing_hir::{BodyOwner, CrateId, DefId, GenericOwner};
use bluing_ty::TyCx;
use bluing_ty::generics::{ParamKind, generics_of};
use bluing_typeck::AssocValue;

use crate::interpret::{AllocId, Evaluator, GlobalAlloc};

/// rustc's `reachable_set`.
pub fn reachable_set(
    ev: &mut Evaluator<'_, '_>,
    krate: CrateId,
    effective_visibilities: &EffectiveVisibilities,
) -> BTreeSet<VisDef> {
    let mut cx = ReachableContext {
        krate,
        any_library: !ev.cx.graph[krate].is_executable(),
        reachable_symbols: BTreeSet::new(),
        worklist: Vec::new(),
    };
    // What other crates can reach.
    for (&def, vis) in effective_visibilities.iter() {
        if vis.is_public_at_level(Level::ReachableThroughImplTrait) {
            cx.worklist.push(def);
        }
    }
    // A generic function's call of a trait method may go to any impl's:
    // the items of trait impls other crates cannot see are reachable too,
    // and a local trait's provided methods.
    let hir = ev.cx.hir;
    let mut modules = vec![ev.cx.resolutions.crate_roots[krate]];
    while let Some(module) = modules.pop() {
        for &item in &hir.modules[module].items {
            match item {
                ModuleItem::Module(child) => modules.push(child),
                ModuleItem::Impl(id) => {
                    if hir.impls[id].trait_ref.is_none()
                        || effective_visibilities.is_reachable(VisDef::Impl(id))
                    {
                        continue;
                    }
                    for &assoc in &hir.impls[id].items {
                        cx.worklist.push(VisDef::Def(assoc_def(assoc)));
                    }
                    if let Some(trait_ref) = ev.cx.impl_trait_ref(id)
                        && is_local(ev.cx, krate, VisDef::Def(DefId::Trait(trait_ref.trait_id)))
                    {
                        for &assoc in &hir.traits[trait_ref.trait_id].items {
                            if let AssocItem::Fn(f) = assoc
                                && hir.functions[f].body.is_some()
                            {
                                cx.worklist.push(VisDef::Def(DefId::Fn(f)));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    cx.propagate(ev);
    cx.reachable_symbols
}

/// Whether `def` is generic in types or constants (rustc's
/// `requires_monomorphization`), counting its parent's parameters.
pub fn requires_monomorphization(cx: &TyCx<'_>, owner: GenericOwner) -> bool {
    generics_of(cx.hir, owner)
        .params
        .iter()
        .any(|param| !matches!(param.kind, ParamKind::Lifetime))
}

/// Whether other crates compile their own copy of `def` (rustc's
/// `cross_crate_inlinable` without optimizations, as the oracle and
/// Bluing compile): constructors, intrinsics, and functions marked
/// `#[inline]` or `#[inline(always)]`.
pub fn cross_crate_inlinable(cx: &TyCx<'_>, def: VisDef) -> bool {
    match def {
        VisDef::Ctor(_) => true,
        VisDef::Def(DefId::Fn(id)) => {
            let function = &cx.hir.functions[id];
            function.is_intrinsic()
                || matches!(function.inline, InlineAttr::Hint | InlineAttr::Always)
        }
        _ => false,
    }
}

/// Whether everything function `def` mentions is reachable when it is:
/// other crates may compile it themselves (generic or inlinable), or call
/// it in their constants (a `const fn`, which may return pointers to other
/// functions).
fn recursively_reachable(cx: &TyCx<'_>, def: VisDef) -> bool {
    let VisDef::Def(DefId::Fn(id)) = def else {
        return cross_crate_inlinable(cx, def);
    };
    requires_monomorphization(cx, GenericOwner::Fn(id))
        || cross_crate_inlinable(cx, def)
        || cx.hir.functions[id].is_const
}

fn is_local(cx: &TyCx<'_>, krate: CrateId, def: VisDef) -> bool {
    cx.hir.modules[def.parent_module(cx.hir)].krate == krate
}

fn assoc_def(item: AssocItem) -> DefId {
    bluing_hir::effective_vis::assoc_def(item)
}

struct ReachableContext {
    krate: CrateId,
    /// Whether other crates link to this one (rustc's `any_library`).
    any_library: bool,
    /// What must be exported, in the linking sense.
    reachable_symbols: BTreeSet<VisDef>,
    /// Items whose bodies or values to scan.
    worklist: Vec<VisDef>,
}

impl ReachableContext {
    /// Marks what the items on the worklist touch.
    fn propagate(&mut self, ev: &mut Evaluator<'_, '_>) {
        let mut scanned = BTreeSet::new();
        while let Some(item) = self.worklist.pop() {
            if scanned.insert(item) {
                self.propagate_node(ev, item);
            }
        }
    }

    fn propagate_node(&mut self, ev: &mut Evaluator<'_, '_>, item: VisDef) {
        // A library's reachable items stay linkable after it is compiled;
        // an executable exports only items marked to be (none: scripts
        // cannot write `#[no_mangle]` or `#[export_name]`).
        if self.any_library {
            self.reachable_symbols.insert(item);
        }
        let hir = ev.cx.hir;
        match item {
            VisDef::Def(DefId::Fn(id)) => match hir.functions[id].container {
                // A trait's provided method is scanned whatever it is.
                Container::Trait(_) => {
                    if hir.functions[id].body.is_some() {
                        self.visit_body(ev, BodyOwner::Fn(id));
                    }
                }
                Container::Module(_) | Container::Impl(_) => {
                    if recursively_reachable(ev.cx, item) {
                        self.visit_body(ev, BodyOwner::Fn(id));
                    }
                }
            },
            VisDef::Def(DefId::Const(id)) => match hir.consts[id].container {
                // Only what ends up in a constant's value is reachable;
                // the rest only evaluates it.
                Container::Module(_) => {
                    let substs = ev.cx.interner.substs(Vec::new());
                    if let Ok(value) = ev.eval_const(id, substs) {
                        self.propagate_from_alloc(ev, value.alloc);
                    }
                }
                Container::Trait(_) | Container::Impl(_) => {
                    if hir.consts[id].body.is_some() {
                        self.visit_body(ev, BodyOwner::Const(id));
                    }
                }
            },
            VisDef::Def(DefId::Static(id)) => {
                if let Ok(alloc) = ev.eval_static(id) {
                    self.propagate_from_alloc(ev, alloc);
                }
            }
            // Nothing to scan: modules, types, traits, variants, fields,
            // constructors, impls and imports.
            VisDef::Def(
                DefId::Module(_)
                | DefId::Struct(_)
                | DefId::Enum(_)
                | DefId::Variant(_)
                | DefId::Trait(_)
                | DefId::TypeAlias(_),
            )
            | VisDef::Ctor(_)
            | VisDef::Field(..)
            | VisDef::Impl(_)
            | VisDef::Import(_) => {}
        }
    }

    /// The paths and method calls of a body, and of the anonymous
    /// constants in it, as rustc's visitor of nested bodies sees them.
    fn visit_body(&mut self, ev: &mut Evaluator<'_, '_>, owner: BodyOwner) {
        // An intrinsic has no body to scan.
        if !ev.cx.bodies.contains_key(&owner) {
            return;
        }
        let Some(results) = ev.q.typeck(ev.cx, owner) else {
            return;
        };
        let body = &ev.cx.bodies[&owner];
        let mut stack = vec![body.root];
        let mut found = Vec::new();
        while let Some(expr) = stack.pop() {
            match &body.exprs[expr] {
                Expr::Path(PathExpr::Item(path)) => {
                    if let Some(def) = path_def(body, &results, expr, path) {
                        found.push(def);
                    }
                }
                Expr::MethodCall { .. } => {
                    if let Some(&id) = results.method_calls.get(expr) {
                        found.push(VisDef::Def(DefId::Fn(id)));
                    }
                }
                _ => {}
            }
            let mut children = Vec::new();
            body.walk_child_exprs(expr, |child| children.push(child));
            stack.extend(children.into_iter().rev());
        }
        for def in found {
            self.propagate_item(ev.cx, def);
        }
        let nested: Vec<BodyOwner> = (ev.cx.anon_consts.iter())
            .filter(|(id, anon)| {
                anon.parent == ScopeOrigin::Body(owner)
                    && ev.cx.bodies.contains_key(&BodyOwner::AnonConst(*id))
            })
            .map(|(id, _)| BodyOwner::AnonConst(id))
            .collect();
        for nested in nested {
            self.visit_body(ev, nested);
        }
    }

    /// Finds what a constant's or static's value points to, but not what
    /// only evaluating it needed.
    fn propagate_from_alloc(&mut self, ev: &mut Evaluator<'_, '_>, alloc: AllocId) {
        if !self.any_library {
            return;
        }
        let Some(GlobalAlloc::Memory(memory)) = ev.q.eval.globals.allocs.get(&alloc) else {
            return;
        };
        let pointers: Vec<AllocId> = memory.provenance.values().map(|p| p.alloc).collect();
        for pointer in pointers {
            // A static's allocation is its memory once it is evaluated.
            if let Some(id) = ev.q.eval.globals.static_of(pointer) {
                self.propagate_item(ev.cx, VisDef::Def(DefId::Static(id)));
                continue;
            }
            match ev.q.eval.globals.allocs.get(&pointer) {
                Some(GlobalAlloc::Static(_)) => unreachable!("statics are found above"),
                Some(&GlobalAlloc::Function { callable, substs }) => {
                    let def = match callable {
                        bluing_ty::ty::CallableId::Fn(id) => VisDef::Def(DefId::Fn(id)),
                        bluing_ty::ty::CallableId::StructCtor(id) => {
                            VisDef::Ctor(CtorOf::Struct(id))
                        }
                        bluing_ty::ty::CallableId::VariantCtor(id) => {
                            VisDef::Ctor(CtorOf::Variant(id))
                        }
                    };
                    self.propagate_item(ev.cx, def);
                    let args = ev.cx.interner.args(substs).to_vec();
                    let mut defs = Vec::new();
                    bluing_ty::privacy::visit_arg_defs(ev.cx, &args, &mut |_, def| defs.push(def));
                    for def in defs {
                        self.propagate_item(ev.cx, def);
                    }
                }
                Some(GlobalAlloc::Memory(_)) => self.propagate_from_alloc(ev, pointer),
                None => {}
            }
        }
    }

    fn propagate_item(&mut self, cx: &TyCx<'_>, def: VisDef) {
        if !is_local(cx, self.krate, def) {
            return;
        }
        match def {
            // Their values may be copied into other crates: scan them.
            VisDef::Def(DefId::Const(_) | DefId::Static(_)) => self.worklist.push(def),
            _ if is_recursively_reachable_local(cx, def) => self.worklist.push(def),
            _ => {
                self.reachable_symbols.insert(def);
            }
        }
    }
}

/// Whether everything `def` mentions is reachable once it is (rustc's
/// `is_recursively_reachable_local`).
fn is_recursively_reachable_local(cx: &TyCx<'_>, def: VisDef) -> bool {
    let hir = cx.hir;
    match def {
        VisDef::Def(DefId::Fn(id)) => match hir.functions[id].container {
            Container::Trait(_) => hir.functions[id].body.is_some(),
            Container::Module(_) | Container::Impl(_) => recursively_reachable(cx, def),
        },
        VisDef::Def(DefId::Const(id)) => match hir.consts[id].container {
            Container::Trait(_) => hir.consts[id].body.is_some(),
            Container::Impl(_) => true,
            Container::Module(_) => false,
        },
        _ => false,
    }
}

/// What a path expression names, as rustc's `qpath_res`: a function,
/// constant or static, or the constructor a struct or variant is as a
/// value.
fn path_def(
    body: &bluing_hir::Body,
    results: &bluing_typeck::TypeckResults,
    expr: ExprId,
    path: &bluing_hir::hir::Path,
) -> Option<VisDef> {
    if let Some(value) = results.assoc_values.get(expr) {
        return Some(match *value {
            AssocValue::Fn(id) => VisDef::Def(DefId::Fn(id)),
            AssocValue::Const(id) => VisDef::Def(DefId::Const(id)),
            AssocValue::Variant(id) => VisDef::Ctor(CtorOf::Variant(id)),
        });
    }
    match body.path_res(path)?.base {
        Res::Def(DefId::Struct(id)) => Some(VisDef::Ctor(CtorOf::Struct(id))),
        Res::Def(DefId::Variant(id)) => Some(VisDef::Ctor(CtorOf::Variant(id))),
        Res::Def(def @ (DefId::Fn(_) | DefId::Const(_) | DefId::Static(_))) => {
            Some(VisDef::Def(def))
        }
        // `Self` as a constructor, and const parameters, name no item.
        _ => None,
    }
}
