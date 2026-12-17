//! Effective visibilities: how far each definition of a crate can be
//! reached from other crates, at four levels, as rustc's
//! `rustc_middle::middle::privacy` describes them. Name resolution computes
//! what imports make visible (`resolve.rs`, rustc_resolve's
//! `effective_visibilities.rs`); `bluing-ty` adds what the interfaces of
//! reachable items leak (rustc_privacy's `EmbargoVisitor`).

mod resolve;

pub use resolve::compute_effective_visibilities;

use std::cmp::Ordering;
use std::collections::BTreeMap;

use crate::hir::{AssocItem, Container, Fields, Hir};
use crate::resolve::{FieldOwner, Visibility};
use crate::{DefId, ImplId, ImportId, ModuleId, Resolutions, StructId, VariantId};

/// The levels of effective visibility, from the least direct.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Level {
    /// `Reachable`, and also leaked through a return position `impl Trait`.
    ReachableThroughImplTrait,
    /// Re-exported, or leaked through an interface: the type `T` a public
    /// `fn f() -> T` returns can be had by other crates even when they
    /// cannot name it.
    Reachable,
    /// Accessible directly or through `use` re-exports.
    Reexported,
    /// Accessible without re-exports.
    Direct,
}

impl Level {
    pub const ALL: [Level; 4] = [
        Level::Direct,
        Level::Reexported,
        Level::Reachable,
        Level::ReachableThroughImplTrait,
    ];
}

/// A definition of the crate with an effective visibility: rustc's local
/// definitions, among which constructors, fields and impls have their own.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VisDef {
    /// A module, item, variant or associated item.
    Def(DefId),
    Ctor(CtorOf),
    Field(FieldOwner, usize),
    Impl(ImplId),
    Import(ImportId),
}

/// What a constructor constructs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CtorOf {
    Struct(StructId),
    Variant(VariantId),
}

/// A definition's visibility at each level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffectiveVisibility {
    direct: Visibility,
    reexported: Visibility,
    reachable: Visibility,
    reachable_through_impl_trait: Visibility,
}

impl EffectiveVisibility {
    pub fn at_level(&self, level: Level) -> Visibility {
        match level {
            Level::Direct => self.direct,
            Level::Reexported => self.reexported,
            Level::Reachable => self.reachable,
            Level::ReachableThroughImplTrait => self.reachable_through_impl_trait,
        }
    }

    fn at_level_mut(&mut self, level: Level) -> &mut Visibility {
        match level {
            Level::Direct => &mut self.direct,
            Level::Reexported => &mut self.reexported,
            Level::Reachable => &mut self.reachable,
            Level::ReachableThroughImplTrait => &mut self.reachable_through_impl_trait,
        }
    }

    pub fn is_public_at_level(&self, level: Level) -> bool {
        self.at_level(level) == Visibility::Public
    }

    pub const fn from_vis(vis: Visibility) -> EffectiveVisibility {
        EffectiveVisibility {
            direct: vis,
            reexported: vis,
            reachable: vis,
            reachable_through_impl_trait: vis,
        }
    }

    /// The narrower of the two at each level.
    #[must_use]
    pub fn min(mut self, other: EffectiveVisibility, hir: &Hir) -> Self {
        for level in Level::ALL {
            let vis = self.at_level_mut(level);
            if vis.partial_cmp(other.at_level(level), hir) == Some(Ordering::Greater) {
                *vis = other.at_level(level);
            }
        }
        self
    }
}

/// The effective visibilities of the definitions (or, while resolving,
/// import bindings) reachable from other crates.
#[derive(Clone, Debug)]
pub struct EffectiveVisibilities<Id = VisDef> {
    map: BTreeMap<Id, EffectiveVisibility>,
}

impl<Id> Default for EffectiveVisibilities<Id> {
    fn default() -> Self {
        EffectiveVisibilities {
            map: BTreeMap::new(),
        }
    }
}

impl EffectiveVisibilities {
    pub fn is_public_at_level(&self, id: VisDef, level: Level) -> bool {
        self.effective_vis(&id)
            .is_some_and(|vis| vis.is_public_at_level(level))
    }

    /// Whether other crates can reach `id` (`Level::Reachable`).
    pub fn is_reachable(&self, id: VisDef) -> bool {
        self.is_public_at_level(id, Level::Reachable)
    }

    /// Raises `id`'s effective visibility to `eff_vis` at each level where
    /// that is wider.
    pub fn update_eff_vis(&mut self, id: VisDef, eff_vis: &EffectiveVisibility, hir: &Hir) {
        let current = self.map.entry(id).or_insert(*eff_vis);
        for level in Level::ALL {
            let vis = eff_vis.at_level(level);
            if vis.greater_than(current.at_level(level), hir) {
                *current.at_level_mut(level) = vis;
            }
        }
    }
}

impl<Id: Ord + Clone> EffectiveVisibilities<Id> {
    pub fn iter(&self) -> impl Iterator<Item = (&Id, &EffectiveVisibility)> {
        self.map.iter()
    }

    pub fn effective_vis(&self, id: &Id) -> Option<&EffectiveVisibility> {
        self.map.get(id)
    }

    pub fn effective_vis_or_private(
        &mut self,
        id: Id,
        private_vis: impl FnOnce() -> Visibility,
    ) -> &mut EffectiveVisibility {
        self.map
            .entry(id)
            .or_insert_with(|| EffectiveVisibility::from_vis(private_vis()))
    }

    /// Updates `id` from what it inherits at `level` (and the levels less
    /// direct), at most `max_vis`; whether anything changed. As rustc's
    /// `EffectiveVisibilities::update`.
    pub fn update(
        &mut self,
        id: Id,
        max_vis: Option<Visibility>,
        private_vis: Visibility,
        inherited: EffectiveVisibility,
        level: Level,
        hir: &Hir,
    ) -> bool {
        let mut changed = false;
        let current = self.effective_vis_or_private(id, || private_vis);
        let mut inherited_at_prev_level = inherited.at_level(level);
        let mut calculated = inherited_at_prev_level;
        for l in Level::ALL {
            if level >= l {
                let inherited_at_level = inherited.at_level(l);
                // Not recalculated if what is inherited did not change from
                // the previous level.
                if !(inherited_at_prev_level == inherited_at_level && level != l) {
                    calculated = match max_vis {
                        Some(max_vis)
                            if inherited_at_level.partial_cmp(max_vis, hir)
                                == Some(Ordering::Greater) =>
                        {
                            max_vis
                        }
                        _ => inherited_at_level,
                    };
                }
                // An effective visibility never decreases.
                let current_at_level = current.at_level_mut(l);
                if calculated.partial_cmp(*current_at_level, hir) == Some(Ordering::Greater) {
                    changed = true;
                    *current_at_level = calculated;
                }
                inherited_at_prev_level = inherited_at_level;
            }
        }
        changed
    }
}

impl VisDef {
    /// The module the definition is in (rustc's
    /// `parent_module_from_def_id`): a module's parent, a crate root itself.
    pub fn parent_module(self, hir: &Hir) -> ModuleId {
        match self {
            VisDef::Def(def) => def_module(hir, def),
            VisDef::Ctor(CtorOf::Struct(s)) | VisDef::Field(FieldOwner::Struct(s), _) => {
                hir.structs[s].module
            }
            VisDef::Ctor(CtorOf::Variant(v)) | VisDef::Field(FieldOwner::Variant(v), _) => {
                hir.enums[hir.variants[v].parent].module
            }
            VisDef::Impl(id) => hir.impls[id].module,
            VisDef::Import(id) => hir.imports[id].module,
        }
    }

    /// The visibility the definition is declared with (rustc's
    /// `local_visibility`).
    pub fn visibility(self, hir: &Hir, resolutions: &Resolutions) -> Visibility {
        match self {
            VisDef::Def(DefId::Module(m)) if hir.modules[m].parent.is_none() => Visibility::Public,
            VisDef::Def(def) => resolutions.def_visibilities[&def],
            // The constructor is only as visible as the least visible field.
            VisDef::Ctor(CtorOf::Struct(s)) => {
                let vis = resolutions.def_visibilities[&DefId::Struct(s)];
                resolutions.field_visibilities[&FieldOwner::Struct(s)]
                    .iter()
                    .fold(vis, |acc, &field| acc.min(field, hir))
            }
            VisDef::Ctor(CtorOf::Variant(v)) => resolutions.def_visibilities[&DefId::Variant(v)],
            VisDef::Field(owner, index) => resolutions.field_visibilities[&owner][index],
            VisDef::Impl(id) => Visibility::Restricted(hir.impls[id].module),
            VisDef::Import(id) => resolutions.import_visibilities[id],
        }
    }

    /// The constructor of a struct or variant that has one (tuple and unit
    /// ones), as rustc's `ctor_def_id`.
    pub fn ctor(hir: &Hir, of: CtorOf) -> Option<VisDef> {
        let fields = match of {
            CtorOf::Struct(s) => &hir.structs[s].fields,
            CtorOf::Variant(v) => &hir.variants[v].fields,
        };
        (!matches!(fields, Fields::Record(_))).then_some(VisDef::Ctor(of))
    }
}

/// The module a definition is in.
fn def_module(hir: &Hir, def: DefId) -> ModuleId {
    let container_module = |container: Container| match container {
        Container::Module(m) => m,
        Container::Trait(t) => hir.traits[t].module,
        Container::Impl(i) => hir.impls[i].module,
    };
    match def {
        DefId::Module(m) => hir.modules[m].parent.unwrap_or(m),
        DefId::Struct(s) => hir.structs[s].module,
        DefId::Enum(e) => hir.enums[e].module,
        DefId::Variant(v) => hir.enums[hir.variants[v].parent].module,
        DefId::Fn(f) => container_module(hir.functions[f].container),
        DefId::Trait(t) => hir.traits[t].module,
        DefId::TypeAlias(t) => container_module(hir.type_aliases[t].container),
        DefId::Const(c) => container_module(hir.consts[c].container),
        DefId::Static(s) => hir.statics[s].module,
    }
}

/// The definition an associated item is.
pub fn assoc_def(item: AssocItem) -> DefId {
    match item {
        AssocItem::Fn(id) => DefId::Fn(id),
        AssocItem::Const(id) => DefId::Const(id),
        AssocItem::TypeAlias(id) => DefId::TypeAlias(id),
    }
}
