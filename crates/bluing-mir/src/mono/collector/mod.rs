//! The monomorphization collector, as rustc's
//! `rustc_monomorphize/src/collector.rs` with its lazy strategy: from the
//! roots (the functions a library exports compiled, and every static),
//! every function instance and static the code uses, found in the runtime
//! MIR of each instance (its blocks that run once monomorphized), in the
//! values of the constants it uses, and in statics' values. The constants
//! of everything mentioned (also where code would be removed) are
//! evaluated with the instance's arguments, so that their failures are
//! reported where rustc reports them.
//!
//! `std` is compiled with the script, so its instances are collected like
//! the script's; its bodies are trusted. rustc's panic functions for
//! assertions are not collected: a panic aborts (`unreachable`). No type
//! needs dropping until `Drop` (milestone 6), so drops collect no glue.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use bluing_base::{Code, Diagnostic, FileId, TextRange};
use bluing_hir::{BodyOwner, CrateId, StaticId};
use bluing_ty::ty::{CallableId, Substs, Ty, TyKind};

mod roots;
pub use roots::{Entry, entry};
mod used;

use super::Reachability;
use super::instance::{self, Instance, InstanceDef, NotSupported};
use super::mentioned::{MentionedItem, mentioned_items, mono_reachable};
use crate::interpret::{AllocId, Evaluator, GlobalAlloc};
use crate::mir::visit::Visitor;
use crate::mir::{Body, Constant, ConstantValue, Location};

/// rustc's default `recursion_limit`.
const RECURSION_LIMIT: usize = 128;

/// Something code generation compiles: a function instance or a static.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MonoItem {
    Fn(Instance),
    Static(StaticId),
}

/// Where a use is: a file and range.
pub type Span = Option<(FileId, TextRange)>;

/// What the collector found.
pub struct MonoItems {
    /// Every item used.
    pub items: BTreeSet<MonoItem>,
    /// The bodies of the clone shims among them.
    pub shims: BTreeMap<Ty, Rc<Body>>,
    /// The bodies of the constructors among them, generic over their
    /// types' parameters.
    pub ctors: BTreeMap<CallableId, Rc<Body>>,
    /// The functions the host provides that code uses, in the order first
    /// found: the module's imports. (rustc leaves them to the linker.)
    pub imports: Vec<Instance>,
    pub diagnostics: Vec<Diagnostic>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// Items code generation needs.
    Used,
    /// Items only mentioned: their constants are evaluated, nothing is
    /// collected.
    Mentioned,
}

/// Collects what `crates` need compiled, from their roots.
pub fn collect(ev: &mut Evaluator<'_, '_>, crates: &[(CrateId, &Reachability)]) -> MonoItems {
    let mut collector = Collector {
        visited: BTreeSet::new(),
        mentioned: BTreeSet::new(),
        recursion_depths: BTreeMap::new(),
        shims: BTreeMap::new(),
        ctors: BTreeMap::new(),
        imports: Vec::new(),
        diagnostics: Vec::new(),
        fatal: false,
    };
    for &(krate, reachability) in crates {
        for root in roots::roots(ev, krate, reachability) {
            if collector.fatal {
                break;
            }
            if collector.visited.insert(root) {
                collector.collect_items_rec(ev, root, None, Mode::Used);
            }
        }
    }
    MonoItems {
        items: collector.visited,
        shims: collector.shims,
        ctors: collector.ctors,
        imports: collector.imports,
        diagnostics: collector.diagnostics,
    }
}

struct Collector {
    /// Items collected or being collected.
    visited: BTreeSet<MonoItem>,
    /// Items whose constants were evaluated as only mentioned.
    mentioned: BTreeSet<MonoItem>,
    /// How deep each definition is instantiated within itself.
    recursion_depths: BTreeMap<InstanceDef, usize>,
    shims: BTreeMap<Ty, Rc<Body>>,
    ctors: BTreeMap<CallableId, Rc<Body>>,
    imports: Vec<Instance>,
    diagnostics: Vec<Diagnostic>,
    /// The recursion limit was reached: rustc stops there.
    fatal: bool,
}

/// Items found, each with where it was first found, and the functions
/// the host provides among the functions used.
#[derive(Default)]
struct Found {
    items: Vec<(MonoItem, Span)>,
    foreign: Vec<Instance>,
}

impl Found {
    fn push(&mut self, item: MonoItem, span: Span) {
        if !self.items.iter().any(|(other, _)| *other == item) {
            self.items.push((item, span));
        }
    }

    /// A function used: an item, or an import if the host provides it
    /// (rustc's `should_codegen_locally`).
    fn push_fn(&mut self, ev: &Evaluator<'_, '_>, instance: Instance, span: Span) {
        if instance::is_foreign(ev, instance) {
            if !self.foreign.contains(&instance) {
                self.foreign.push(instance);
            }
        } else {
            self.push(MonoItem::Fn(instance), span);
        }
    }
}

impl Collector {
    fn collect_items_rec(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        item: MonoItem,
        span: Span,
        mode: Mode,
    ) {
        let mut used = Found::default();
        let mut mentioned = Found::default();
        let mut depth_reset = None;
        match item {
            MonoItem::Static(id) => {
                // Statics are evaluated anyway; mentioned, there is nothing
                // more to do.
                if mode == Mode::Used
                    && let Ok(alloc) = ev.eval_static(id)
                {
                    let loc = ev.cx.hir.statics[id].loc;
                    for pointer in pointers_in(ev, alloc) {
                        self.collect_alloc(ev, pointer, Some((loc.file, loc.range)), &mut used);
                    }
                }
            }
            MonoItem::Fn(instance) => {
                match self.check_recursion_limit(ev, instance, span) {
                    Some(reset) => depth_reset = Some(reset),
                    None => return,
                }
                self.items_of_instance(ev, instance, mode, &mut used, &mut mentioned);
            }
        }
        if self.fatal {
            return;
        }
        if mode == Mode::Used {
            used.items.retain(|(item, _)| self.visited.insert(*item));
            for instance in used.foreign.drain(..) {
                if !self.imports.contains(&instance) {
                    self.imports.push(instance);
                }
            }
        }
        mentioned
            .items
            .retain(|(item, _)| !self.visited.contains(item) && self.mentioned.insert(*item));
        if mode == Mode::Mentioned {
            assert!(used.items.is_empty(), "mentioned items use nothing");
        } else {
            for (item, span) in used.items {
                self.collect_items_rec(ev, item, span, Mode::Used);
                if self.fatal {
                    return;
                }
            }
        }
        // After the used ones, so an item both used and mentioned is
        // collected as used.
        for (item, span) in mentioned.items {
            self.collect_items_rec(ev, item, span, Mode::Mentioned);
            if self.fatal {
                return;
            }
        }
        if let Some((def, depth)) = depth_reset {
            self.recursion_depths.insert(def, depth);
        }
    }

    /// Counts one more instantiation of `instance`'s definition within
    /// itself; past the limit, reports it (fatal) and gives `None`.
    fn check_recursion_limit(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        instance: Instance,
        span: Span,
    ) -> Option<(InstanceDef, usize)> {
        let def = match instance.def {
            InstanceDef::CloneShim(id, _) => InstanceDef::Item(CallableId::Fn(id)),
            other => other,
        };
        let depth = self.recursion_depths.get(&def).copied().unwrap_or(0);
        if depth > RECURSION_LIMIT {
            // Shortened, as rustc shortens it: the arguments may be huge.
            let name = super::print::instance_short(ev.cx, instance, 4);
            let (file, range) = span.unwrap_or_else(|| def_loc(ev, def));
            self.diagnostics.push(Diagnostic::new(
                file,
                range,
                Code::RecursionLimit,
                format!("reached the recursion limit while instantiating `{name}`"),
            ));
            self.fatal = true;
            return None;
        }
        self.recursion_depths.insert(def, depth + 1);
        Some((def, depth))
    }

    /// What `instance`'s runtime MIR uses (its blocks that run) and
    /// mentions, with its required constants evaluated (rustc's
    /// `collect_items_of_instance`).
    fn items_of_instance(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        instance: Instance,
        mode: Mode,
        used: &mut Found,
        mentioned: &mut Found,
    ) {
        let Some(body) = self.instance_body(ev, instance) else {
            return;
        };
        let file = crate::check_consts::mir_owner_loc(ev.cx, body.owner).0;
        let mut collector = used::UsedCollector {
            ev,
            collector: self,
            body: &body,
            file,
            substs: instance.substs,
            used,
            used_mentioned: Vec::new(),
        };
        if mode == Mode::Used {
            for block in mono_reachable(collector.ev, &body, instance.substs) {
                collector.visit_basic_block(block, body.block(block));
            }
        }
        let used_mentioned = std::mem::take(&mut collector.used_mentioned);
        drop(collector);
        // Every required constant, so that a failing one fails here.
        // (rustc gives the values' items no place.)
        let owner_span = Some(crate::check_consts::mir_owner_loc(ev.cx, body.owner));
        for constant in &body.required_consts {
            let pointers = self.eval_constant(ev, constant, instance.substs);
            for pointer in pointers {
                self.collect_alloc(ev, pointer, owner_span, mentioned);
            }
        }
        for (item, location) in mentioned_items(ev, &body) {
            if used_mentioned.contains(&item) {
                continue;
            }
            let span = Some((file, source_range(&body, location)));
            self.visit_mentioned_item(ev, item, instance.substs, span, mentioned);
        }
    }

    /// The MIR of `instance`: a function's runtime MIR, a clone shim's or
    /// a constructor's; intrinsics have none.
    fn instance_body(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        instance: Instance,
    ) -> Option<Rc<Body>> {
        match instance.def {
            InstanceDef::Item(CallableId::Fn(id)) => {
                let mir = ev
                    .runtime_mir(BodyOwner::Fn(id))
                    .expect("the bodies of a crate without errors have MIR");
                Some(mir.body.clone())
            }
            InstanceDef::CloneShim(clone, ty) => Some(
                self.shims
                    .entry(ty)
                    .or_insert_with(|| Rc::new(super::shim::build_clone_shim(ev, clone, ty)))
                    .clone(),
            ),
            InstanceDef::Item(ctor) => Some(
                self.ctors
                    .entry(ctor)
                    .or_insert_with(|| Rc::new(super::shim::build_adt_ctor(ev, ctor)))
                    .clone(),
            ),
            InstanceDef::Intrinsic(_) => None,
        }
    }

    fn visit_mentioned_item(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        item: MentionedItem,
        substs: Substs,
        span: Span,
        output: &mut Found,
    ) {
        match item {
            MentionedItem::Fn(ty) => {
                let ty = instance::monomorphize(ev, ty, substs);
                // Direct: shims of calls through pointers have no
                // constants of their own.
                self.visit_fn_use(ev, ty, true, span, output);
            }
            MentionedItem::Drop(ty) => {
                let ty = instance::monomorphize(ev, ty, substs);
                visit_drop_use(ev, ty);
            }
        }
    }

    fn visit_fn_use(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        ty: Ty,
        is_direct_call: bool,
        span: Span,
        output: &mut Found,
    ) {
        let TyKind::FnDef(callable, substs) = *ev.cx.interner.kind(ty) else {
            return;
        };
        match instance::resolve(ev, callable, substs) {
            Ok(instance) => match instance.def {
                InstanceDef::Intrinsic(_) => {
                    assert!(is_direct_call, "an intrinsic made a function pointer");
                }
                InstanceDef::Item(_) | InstanceDef::CloneShim(..) => {
                    output.push_fn(ev, instance, span)
                }
            },
            Err(NotSupported(message)) => self.not_supported(span, message),
        }
    }

    fn not_supported(&mut self, span: Span, message: String) {
        let (file, range) = span.expect("a use the collector cannot compile has a place");
        let diagnostic = Diagnostic::new(file, range, Code::NotYetSupported, message);
        if !self.diagnostics.contains(&diagnostic) {
            self.diagnostics.push(diagnostic);
        }
    }

    /// Evaluates `constant` of an instance's body for its `substs`; the
    /// allocations its value points to (rustc's `eval_constant`). A
    /// failure was reported where the constant is.
    fn eval_constant(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        constant: &Constant,
        substs: Substs,
    ) -> Vec<AllocId> {
        let result = match constant.value {
            ConstantValue::Unevaluated {
                def: crate::mir::ConstDef::Item(id),
                substs: args,
            } => {
                let args = instance::monomorphize_substs(ev, args, substs);
                ev.eval_const(id, args).map(|value| vec![value.alloc])
            }
            ConstantValue::Unevaluated {
                def: crate::mir::ConstDef::Anon(id),
                ..
            } => ev.eval_anon_bits(id).map(|_| Vec::new()),
            ConstantValue::Promoted {
                owner,
                index,
                substs: args,
            } => {
                let args = instance::monomorphize_substs(ev, args, substs);
                ev.eval_promoted(owner, index, args)
                    .map(|value| vec![value.alloc])
            }
            ConstantValue::StaticRef(id) => Ok(vec![ev.q.eval.globals.static_alloc(id)]),
            ConstantValue::Scalar(_)
            | ConstantValue::ZeroSized
            | ConstantValue::Str(_)
            | ConstantValue::ByteStr(_)
            | ConstantValue::Ty(_) => Ok(Vec::new()),
        };
        match result {
            Ok(allocs) => allocs,
            Err(crate::interpret::EvalError::TooGeneric) => {
                unreachable!("collection evaluates constants with every parameter known")
            }
            Err(_) => Vec::new(),
        }
    }

    /// What a constant's or static's memory points to (rustc's
    /// `collect_alloc`): statics, functions, and the memory in between.
    /// `span` is where the constant or static whose value it is is used.
    fn collect_alloc(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        alloc: AllocId,
        span: Span,
        output: &mut Found,
    ) {
        if let Some(id) = ev.q.eval.globals.static_of(alloc) {
            output.push(MonoItem::Static(id), span);
            return;
        }
        match ev.q.eval.globals.allocs.get(&alloc) {
            Some(GlobalAlloc::Memory(_)) => {
                for pointer in pointers_in(ev, alloc) {
                    self.collect_alloc(ev, pointer, span, output);
                }
            }
            Some(&GlobalAlloc::Function { callable, substs }) => {
                match instance::resolve(ev, callable, substs) {
                    Ok(instance) => output.push_fn(ev, instance, span),
                    Err(NotSupported(message)) => self.not_supported(span, message),
                }
            }
            Some(GlobalAlloc::Static(_)) => unreachable!("statics are found above"),
            None => {}
        }
    }
}

/// The allocations global memory `alloc` points to.
fn pointers_in(ev: &Evaluator<'_, '_>, alloc: AllocId) -> Vec<AllocId> {
    match ev.q.eval.globals.allocs.get(&alloc) {
        Some(GlobalAlloc::Memory(memory)) => memory.provenance.values().map(|p| p.alloc).collect(),
        _ => Vec::new(),
    }
}

/// A drop of `ty` (rustc's `visit_drop_use`): its drop glue, which no
/// type has until `Drop` (milestone 6), so a drop calls nothing.
fn visit_drop_use(ev: &mut Evaluator<'_, '_>, ty: Ty) {
    let needs_drop = ev.env.needs_drop(ev.cx, ev.q, ty);
    assert!(!needs_drop, "no type has drop glue before `Drop`");
}

fn source_range(body: &Body, location: Location) -> TextRange {
    let block = body.block(location.block);
    match block.statements.get(location.statement_index) {
        Some(statement) => statement.source_info.range,
        None => block.terminator().source_info.range,
    }
}

fn def_loc(ev: &Evaluator<'_, '_>, def: InstanceDef) -> (FileId, TextRange) {
    let hir = ev.cx.hir;
    match def {
        InstanceDef::Item(CallableId::Fn(id))
        | InstanceDef::CloneShim(id, _)
        | InstanceDef::Intrinsic(id) => (hir.functions[id].loc.file, hir.functions[id].loc.range),
        InstanceDef::Item(CallableId::StructCtor(id)) => {
            (hir.structs[id].loc.file, hir.structs[id].loc.range)
        }
        InstanceDef::Item(CallableId::VariantCtor(id)) => {
            (hir.variants[id].loc.file, hir.variants[id].loc.range)
        }
    }
}
