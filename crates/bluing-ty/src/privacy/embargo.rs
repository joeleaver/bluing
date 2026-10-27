//! rustc_privacy's `EmbargoVisitor`: starting from what name resolution
//! made visible, every type, trait and function named in the interface of
//! a reachable item (its generics, bounds, type, an impl's trait) becomes
//! `Reachable` too, as far as its own visibility allows; fields, variants,
//! constructors and associated items follow their parents; and an impl is
//! as visible as the least visible of its type and trait. Changes go
//! through a queue until nothing changes.

use std::collections::{BTreeMap, HashSet};

use bluing_hir::effective_vis::{
    CtorOf, EffectiveVisibilities, EffectiveVisibility, Level, VisDef, assoc_def,
    compute_effective_visibilities,
};
use bluing_hir::hir::{Container, Fields, GenericParamKind, ModuleItem};
use bluing_hir::resolve::{FieldOwner, Visibility};
use bluing_hir::{CrateId, DefId, GenericOwner, GenericParamId, ImplId, ModuleId};

use super::{DefIdVisitor, def_ids_to_impls, is_local, of_impl};
use crate::TyCx;
use crate::generics::hir_params;
use crate::ty::{AdtId, CallableId, TyKind};

/// The effective visibilities of `krate`'s definitions: what other crates
/// can name or reach (rustc's `effective_visibilities` query).
pub fn effective_visibilities(cx: &mut TyCx<'_>, krate: CrateId) -> EffectiveVisibilities {
    let resolved = compute_effective_visibilities(cx.hir, cx.resolutions, krate);
    let mut items = Vec::new();
    free_items(cx, cx.resolutions.crate_roots[krate], &mut items);
    let impls: Vec<ImplId> = (items.iter())
        .filter_map(|item| match item {
            VisDef::Impl(id) => Some(*id),
            _ => None,
        })
        .collect();
    let def_ids_to_impls = def_ids_to_impls(cx, krate, &impls);
    let mut visitor = EmbargoVisitor {
        krate,
        effective_visibilities: resolved,
        queue: Queue::default(),
        def_ids_to_impls,
    };
    for item in items {
        visitor.check_def_id(cx, item);
    }
    while let Some(def) = visitor.queue.pop() {
        visitor.check_def_id(cx, def);
    }
    visitor.effective_visibilities
}

/// The items of `module` and its modules, each before what it contains,
/// as rustc lists a crate's free items.
fn free_items(cx: &TyCx<'_>, module: ModuleId, items: &mut Vec<VisDef>) {
    for &item in &cx.hir.modules[module].items {
        let def = match item {
            ModuleItem::Module(id) => DefId::Module(id),
            ModuleItem::Struct(id) => DefId::Struct(id),
            ModuleItem::Enum(id) => DefId::Enum(id),
            ModuleItem::Fn(id) => DefId::Fn(id),
            ModuleItem::Trait(id) => DefId::Trait(id),
            ModuleItem::TypeAlias(id) => DefId::TypeAlias(id),
            ModuleItem::Const(id) => DefId::Const(id),
            ModuleItem::Static(id) => DefId::Static(id),
            ModuleItem::Impl(id) => {
                items.push(VisDef::Impl(id));
                continue;
            }
            ModuleItem::Import(id) => {
                items.push(VisDef::Import(id));
                continue;
            }
        };
        items.push(VisDef::Def(def));
        if let ModuleItem::Module(child) = item {
            free_items(cx, child, items);
        }
    }
}

/// A set that pops what was inserted last, as rustc's `IndexSet` queue.
#[derive(Default)]
struct Queue {
    items: Vec<VisDef>,
    set: HashSet<VisDef>,
}

impl Queue {
    fn insert(&mut self, def: VisDef) {
        if self.set.insert(def) {
            self.items.push(def);
        }
    }

    fn pop(&mut self) -> Option<VisDef> {
        let def = self.items.pop()?;
        self.set.remove(&def);
        Some(def)
    }
}

struct EmbargoVisitor {
    krate: CrateId,
    effective_visibilities: EffectiveVisibilities,
    /// Items whose effective visibility changed, to check again.
    queue: Queue,
    /// The impls whose type or trait names each definition.
    def_ids_to_impls: BTreeMap<VisDef, Vec<ImplId>>,
}

impl EmbargoVisitor {
    fn get(&self, def: VisDef) -> Option<EffectiveVisibility> {
        self.effective_visibilities.effective_vis(&def).copied()
    }

    /// Updates `def` from what it inherits, at most its own visibility.
    fn update(&mut self, cx: &TyCx<'_>, def: VisDef, inherited: EffectiveVisibility, level: Level) {
        let nominal_vis = def.visibility(cx.hir, cx.resolutions);
        self.update_eff_vis(cx, def, inherited, Some(nominal_vis), level);
    }

    fn update_eff_vis(
        &mut self,
        cx: &TyCx<'_>,
        def: VisDef,
        inherited: EffectiveVisibility,
        max_vis: Option<Visibility>,
        level: Level,
    ) -> bool {
        let private_vis = Visibility::Restricted(def.parent_module(cx.hir));
        if max_vis == Some(private_vis) {
            return false;
        }
        self.effective_visibilities
            .update(def, max_vis, private_vis, inherited, level, cx.hir)
    }

    /// Updates what is nested in `def` and marks what its interface names
    /// as reachable.
    fn check_def_id(&mut self, cx: &mut TyCx<'_>, def: VisDef) {
        let item_ev = self.get(def);
        let hir = cx.hir;
        match def {
            // The interface is empty; a module's items are checked on their
            // own.
            VisDef::Def(DefId::Module(_)) | VisDef::Import(_) => {}
            VisDef::Def(
                DefId::Const(_) | DefId::Static(_) | DefId::Fn(_) | DefId::TypeAlias(_),
            ) => {
                if let Some(item_ev) = item_ev {
                    let mut reach = self.reach(def, item_ev, Level::Reachable);
                    reach.generics(cx);
                    reach.predicates(cx);
                    reach.ty(cx);
                }
            }
            VisDef::Def(DefId::Trait(id)) => {
                if let Some(item_ev) = item_ev {
                    let mut reach = self.reach(def, item_ev, Level::Reachable);
                    reach.generics(cx);
                    reach.predicates(cx);
                    for &item in &hir.traits[id].items {
                        let item = VisDef::Def(assoc_def(item));
                        self.update(cx, item, item_ev, Level::Reachable);
                        self.check_assoc_item(cx, item, item_ev);
                    }
                }
            }
            VisDef::Impl(id) => {
                // An impl is reachable when the outermost definitions of its
                // type and trait are: type inference can use
                // `impl ReachableTrait<Unreachable> for Reachable<Unreachable>`
                // in other crates.
                let item_ev = of_impl(cx, self.krate, id, &self.effective_visibilities);
                self.update_eff_vis(cx, def, item_ev, None, Level::Direct);
                let of_trait = hir.impls[id].trait_ref.is_some();
                {
                    let mut reach = self.reach(def, item_ev, Level::Reachable);
                    reach.generics(cx);
                    reach.predicates(cx);
                    reach.ty(cx);
                    if of_trait {
                        reach.trait_ref(cx, id);
                    }
                }
                for &item in &hir.impls[id].items {
                    let item = VisDef::Def(assoc_def(item));
                    let max_vis = (!of_trait).then(|| item.visibility(hir, cx.resolutions));
                    self.update_eff_vis(cx, item, item_ev, max_vis, Level::Direct);
                    if let Some(impl_item_ev) = self.get(item) {
                        self.check_assoc_item(cx, item, impl_item_ev);
                    }
                }
            }
            VisDef::Def(DefId::Enum(id)) => {
                if let Some(item_ev) = item_ev {
                    let mut reach = self.reach(def, item_ev, Level::Reachable);
                    reach.generics(cx);
                    reach.predicates(cx);
                }
                for &variant in &hir.enums[id].variants {
                    let variant_def = VisDef::Def(DefId::Variant(variant));
                    if let Some(item_ev) = item_ev {
                        self.update(cx, variant_def, item_ev, Level::Reachable);
                    }
                    let ctor = VisDef::ctor(hir, CtorOf::Variant(variant));
                    if let Some(variant_ev) = self.get(variant_def) {
                        if let Some(ctor) = ctor {
                            self.update(cx, ctor, variant_ev, Level::Reachable);
                        }
                        let owner = FieldOwner::Variant(variant);
                        for index in 0..field_count(&hir.variants[variant].fields) {
                            let field = VisDef::Field(owner, index);
                            self.update(cx, field, variant_ev, Level::Reachable);
                            self.reach(field, variant_ev, Level::Reachable).ty(cx);
                        }
                        // A reachable variant makes its enum reachable.
                        self.reach(def, variant_ev, Level::Reachable).ty(cx);
                    }
                    if let Some(ctor) = ctor
                        && let Some(ctor_ev) = self.get(ctor)
                    {
                        self.reach(def, ctor_ev, Level::Reachable).ty(cx);
                    }
                }
            }
            VisDef::Def(DefId::Struct(id)) => {
                let owner = FieldOwner::Struct(id);
                if let Some(item_ev) = item_ev {
                    let mut reach = self.reach(def, item_ev, Level::Reachable);
                    reach.generics(cx);
                    reach.predicates(cx);
                    for index in 0..field_count(&hir.structs[id].fields) {
                        let field = VisDef::Field(owner, index);
                        self.update(cx, field, item_ev, Level::Reachable);
                        if let Some(field_ev) = self.get(field) {
                            self.reach(field, field_ev, Level::Reachable).ty(cx);
                        }
                    }
                }
                if let Some(ctor) = VisDef::ctor(hir, CtorOf::Struct(id)) {
                    if let Some(item_ev) = item_ev {
                        self.update(cx, ctor, item_ev, Level::Reachable);
                    }
                    if let Some(ctor_ev) = self.get(ctor) {
                        self.reach(def, ctor_ev, Level::Reachable).ty(cx);
                    }
                }
            }
            VisDef::Def(DefId::Variant(_)) | VisDef::Ctor(_) | VisDef::Field(..) => {
                unreachable!("{def:?} is checked with its parent")
            }
        }
    }

    fn check_assoc_item(&mut self, cx: &mut TyCx<'_>, item: VisDef, item_ev: EffectiveVisibility) {
        let mut reach = self.reach(item, item_ev, Level::Reachable);
        reach.generics(cx);
        reach.predicates(cx);
        // A trait's associated type without a default has no type; the
        // bounds rustc visits here (`explicit_item_bounds`) are among the
        // trait's own predicates in Bluing, visited with the trait's.
        let VisDef::Def(def) = item else {
            unreachable!("associated items are definitions")
        };
        let has_type = match def {
            DefId::TypeAlias(id) => cx.hir.type_aliases[id].ty.is_some(),
            _ => true,
        };
        if has_type {
            reach.ty(cx);
        }
    }

    fn reach(
        &mut self,
        item: VisDef,
        effective_vis: EffectiveVisibility,
        level: Level,
    ) -> ReachEverythingInTheInterface<'_> {
        ReachEverythingInTheInterface {
            effective_vis,
            item,
            ev: self,
            level,
        }
    }
}

/// Marks what an item's interface names as reachable with the item's
/// effective visibility.
struct ReachEverythingInTheInterface<'a> {
    effective_vis: EffectiveVisibility,
    item: VisDef,
    ev: &'a mut EmbargoVisitor,
    level: Level,
}

impl ReachEverythingInTheInterface<'_> {
    /// Const parameters' types and parameters' defaults.
    fn generics(&mut self, cx: &mut TyCx<'_>) {
        let Some(owner) = generic_owner(self.item) else {
            return;
        };
        let params = &hir_params(cx.hir, owner).params;
        for (index, param) in params.iter().enumerate() {
            if let GenericParamKind::Const { .. } = param.kind {
                let ty = cx.const_param_ty(owner, index);
                self.skeleton().visit_ty(cx, ty);
            }
            let id = GenericParamId {
                owner,
                index: index as u32,
            };
            if let Some(default) = cx.param_default_arg(id) {
                self.skeleton().visit_arg(cx, default);
            }
        }
    }

    fn predicates(&mut self, cx: &mut TyCx<'_>) {
        if let Some(owner) = generic_owner(self.item) {
            let clauses = cx.own_predicates(owner);
            self.skeleton().visit_clauses(cx, &clauses);
        }
    }

    /// The item's type (rustc's `type_of`).
    fn ty(&mut self, cx: &mut TyCx<'_>) {
        let ty = match self.item {
            VisDef::Def(DefId::Struct(id)) => cx.adt_identity_ty(AdtId::Struct(id)),
            VisDef::Def(DefId::Enum(id)) => cx.adt_identity_ty(AdtId::Enum(id)),
            VisDef::Def(DefId::Fn(id)) => {
                let substs = cx.identity_substs(GenericOwner::Fn(id));
                cx.interner
                    .intern(TyKind::FnDef(CallableId::Fn(id), substs))
            }
            VisDef::Def(DefId::Const(id)) => cx.items.const_tys[id],
            VisDef::Def(DefId::Static(id)) => cx.items.static_tys[id],
            VisDef::Def(DefId::TypeAlias(id)) => cx.alias_ty(id),
            VisDef::Field(owner, index) => cx.items.fields[&owner][index],
            VisDef::Impl(id) => cx.impl_self_ty(id),
            VisDef::Ctor(CtorOf::Struct(id)) => {
                let substs = cx.identity_substs(GenericOwner::Struct(id));
                cx.interner
                    .intern(TyKind::FnDef(CallableId::StructCtor(id), substs))
            }
            VisDef::Ctor(CtorOf::Variant(id)) => {
                let parent = cx.hir.variants[id].parent;
                let substs = cx.identity_substs(GenericOwner::Enum(parent));
                cx.interner
                    .intern(TyKind::FnDef(CallableId::VariantCtor(id), substs))
            }
            VisDef::Def(DefId::Module(_) | DefId::Variant(_) | DefId::Trait(_))
            | VisDef::Import(_) => unreachable!("{:?} has no type", self.item),
        };
        self.skeleton().visit_ty(cx, ty);
    }

    fn trait_ref(&mut self, cx: &mut TyCx<'_>, id: ImplId) {
        if let Some(trait_ref) = cx.impl_trait_ref(id) {
            self.skeleton().visit_trait(cx, trait_ref);
        }
    }

    /// Queues what an update of `def` may affect.
    fn enqueue_def_id(&mut self, cx: &TyCx<'_>, def: VisDef) {
        let hir = cx.hir;
        let container = |container: Container| match container {
            Container::Module(_) => None,
            Container::Trait(id) => Some(VisDef::Def(DefId::Trait(id))),
            Container::Impl(id) => Some(VisDef::Impl(id)),
        };
        let queued = match def {
            VisDef::Def(DefId::Enum(_) | DefId::Struct(_) | DefId::Trait(_)) => {
                self.ev.queue.insert(def);
                // Every impl naming it, again.
                if let Some(impls) = self.ev.def_ids_to_impls.get(&def) {
                    for &id in impls {
                        self.ev.queue.insert(VisDef::Impl(id));
                    }
                }
                return;
            }
            // Associated items are checked with their trait or impl.
            VisDef::Def(DefId::Fn(id)) => container(hir.functions[id].container).unwrap_or(def),
            VisDef::Def(DefId::TypeAlias(id)) => {
                container(hir.type_aliases[id].container).unwrap_or(def)
            }
            VisDef::Def(DefId::Const(id)) => match container(hir.consts[id].container) {
                Some(parent) => parent,
                None => unreachable!("a type names no free constant"),
            },
            // A constructor updates its whole ADT.
            VisDef::Ctor(CtorOf::Struct(id)) => VisDef::Def(DefId::Struct(id)),
            VisDef::Ctor(CtorOf::Variant(id)) => VisDef::Def(DefId::Enum(hir.variants[id].parent)),
            VisDef::Def(DefId::Module(_) | DefId::Variant(_) | DefId::Static(_))
            | VisDef::Field(..)
            | VisDef::Impl(_)
            | VisDef::Import(_) => unreachable!("{def:?} is not named by a type"),
        };
        self.ev.queue.insert(queued);
    }
}

impl DefIdVisitor for ReachEverythingInTheInterface<'_> {
    fn visit_def_id(&mut self, cx: &mut TyCx<'_>, def: VisDef) {
        if !is_local(cx, self.ev.krate, def) {
            return;
        }
        // Every level but `ReachableThroughImplTrait` is limited to the
        // definition's own visibility: leaking a type farther makes every
        // use of it a privacy error, so it does not count as leaked.
        let max_vis = (self.level != Level::ReachableThroughImplTrait)
            .then(|| def.visibility(cx.hir, cx.resolutions));
        if self
            .ev
            .update_eff_vis(cx, def, self.effective_vis, max_vis, self.level)
        {
            self.enqueue_def_id(cx, def);
        }
    }
}

/// The item whose generic parameters and predicates `def` has.
fn generic_owner(def: VisDef) -> Option<GenericOwner> {
    match def {
        VisDef::Def(DefId::Struct(id)) => Some(GenericOwner::Struct(id)),
        VisDef::Def(DefId::Enum(id)) => Some(GenericOwner::Enum(id)),
        VisDef::Def(DefId::Fn(id)) => Some(GenericOwner::Fn(id)),
        VisDef::Def(DefId::Trait(id)) => Some(GenericOwner::Trait(id)),
        VisDef::Def(DefId::TypeAlias(id)) => Some(GenericOwner::TypeAlias(id)),
        VisDef::Impl(id) => Some(GenericOwner::Impl(id)),
        _ => None,
    }
}

fn field_count(fields: &Fields) -> usize {
    match fields {
        Fields::Record(fields) | Fields::Tuple(fields) => fields.len(),
        Fields::Unit => 0,
    }
}
