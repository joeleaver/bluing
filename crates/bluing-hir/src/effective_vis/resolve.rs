//! The effective visibilities name resolution decides, as rustc_resolve's
//! `effective_visibilities.rs`: from the crate root down the module tree,
//! each name a module binds makes its definition directly visible as far
//! as the module and the name allow, and a re-export chain makes each
//! import and, at its end, the definition visible at the `Reexported`
//! level. Impls are left to `bluing-ty`, which knows their types.

use std::mem;

use super::{CtorOf, EffectiveVisibilities, EffectiveVisibility, Level, VisDef, assoc_def};
use crate::hir::{AssocItem, Fields, Hir, ModuleItem};
use crate::resolve::{
    Binding, BindingSource, FieldOwner, GlobSource, Namespace, ScopeDef, Visibility,
};
use crate::{CrateId, DefId, EnumId, ImportId, ModuleId, Name, Resolutions, TraitId};

/// One binding made by an import, as rustc's import declarations: each
/// import binds a name in each namespace, a glob import each name it
/// brings.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct ImportDecl {
    import: ImportId,
    ns: Namespace,
    name: DeclName,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum DeclName {
    Named(Name),
    /// A trait imported as `_`.
    Unnamed(DefId),
}

/// A name bound in a module, enum or trait, followed along its re-export
/// chain.
#[derive(Clone)]
struct Entry {
    ns: Namespace,
    name: DeclName,
    binding: Binding,
}

/// Where an effective visibility is inherited from.
#[derive(Clone)]
enum ParentId {
    Def(VisDef),
    Import(ImportDecl, Visibility),
}

impl ParentId {
    fn level(&self) -> Level {
        match self {
            ParentId::Def(_) => Level::Direct,
            ParentId::Import(..) => Level::Reexported,
        }
    }
}

/// What has names in the resolver's sense.
#[derive(Clone, Copy)]
enum Scope {
    Module(ModuleId),
    Enum(EnumId),
    Trait(TraitId),
}

struct Visitor<'a> {
    hir: &'a Hir,
    res: &'a Resolutions,
    krate: CrateId,
    defs: EffectiveVisibilities,
    imports: EffectiveVisibilities<ImportDecl>,
    current_private_vis: Visibility,
    changed: bool,
}

/// The effective visibilities of `krate`'s definitions that imports and
/// the module tree decide.
pub fn compute_effective_visibilities(
    hir: &Hir,
    res: &Resolutions,
    krate: CrateId,
) -> EffectiveVisibilities {
    let root = res.crate_roots[krate];
    let mut visitor = Visitor {
        hir,
        res,
        krate,
        defs: EffectiveVisibilities::default(),
        imports: EffectiveVisibilities::default(),
        current_private_vis: Visibility::Restricted(root),
        changed: true,
    };
    visitor.defs.update_eff_vis(
        VisDef::Def(DefId::Module(root)),
        &EffectiveVisibility::from_vis(Visibility::Public),
        hir,
    );
    visitor.set_bindings_effective_visibilities(Scope::Module(root));
    while visitor.changed {
        visitor.changed = false;
        visitor.visit_items(root);
    }
    // An import's own effective visibility is the widest of the bindings
    // it makes.
    let Visitor {
        mut defs, imports, ..
    } = visitor;
    for (decl, eff_vis) in imports.iter() {
        defs.update_eff_vis(VisDef::Import(decl.import), eff_vis, hir);
    }
    defs
}

impl Visitor<'_> {
    /// Visits the items of `module`, and of its modules within, as rustc's
    /// visitor walks the crate.
    fn visit_items(&mut self, module: ModuleId) {
        let hir = self.hir;
        for &item in &hir.modules[module].items {
            match item {
                ModuleItem::Module(child) => {
                    let prev =
                        mem::replace(&mut self.current_private_vis, Visibility::Restricted(child));
                    self.set_bindings_effective_visibilities(Scope::Module(child));
                    self.visit_items(child);
                    self.current_private_vis = prev;
                }
                ModuleItem::Enum(e) => {
                    self.set_bindings_effective_visibilities(Scope::Enum(e));
                    for &variant in &hir.enums[e].variants {
                        let owner = FieldOwner::Variant(variant);
                        for index in 0..field_count(&hir.variants[variant].fields) {
                            self.update_field(
                                VisDef::Field(owner, index),
                                VisDef::Def(DefId::Variant(variant)),
                            );
                        }
                    }
                }
                ModuleItem::Struct(s) => {
                    let owner = FieldOwner::Struct(s);
                    for index in 0..field_count(&hir.structs[s].fields) {
                        self.update_field(
                            VisDef::Field(owner, index),
                            VisDef::Def(DefId::Struct(s)),
                        );
                    }
                }
                ModuleItem::Trait(t) => self.set_bindings_effective_visibilities(Scope::Trait(t)),
                ModuleItem::Fn(_)
                | ModuleItem::Impl(_)
                | ModuleItem::TypeAlias(_)
                | ModuleItem::Const(_)
                | ModuleItem::Static(_)
                | ModuleItem::Import(_) => {}
            }
        }
    }

    /// Updates the effective visibilities of the names `scope` binds, with
    /// their whole re-export chains: the first link inherits from the
    /// scope at the `Direct` level, the rest from the import before them
    /// at the `Reexported` level.
    fn set_bindings_effective_visibilities(&mut self, scope: Scope) {
        let scope_def = VisDef::Def(match scope {
            Scope::Module(m) => DefId::Module(m),
            Scope::Enum(e) => DefId::Enum(e),
            Scope::Trait(t) => DefId::Trait(t),
        });
        for mut entry in self.bindings(scope) {
            let mut parent = ParentId::Def(scope_def);
            loop {
                let import = match entry.binding.source {
                    BindingSource::Item => break,
                    BindingSource::Import(id) | BindingSource::Glob(id) => id,
                };
                let decl = ImportDecl {
                    import,
                    ns: entry.ns,
                    name: entry.name.clone(),
                };
                let priv_vis = self.private_vis(&parent, &entry);
                self.update_import(&decl, entry.binding.vis, &parent, priv_vis);
                parent = ParentId::Import(decl, entry.binding.vis);
                entry = self.source(&entry);
            }
            if let ScopeDef::Def(def) = entry.binding.def {
                let def = match (def, entry.ns) {
                    (DefId::Struct(s), Namespace::Values) => VisDef::Ctor(CtorOf::Struct(s)),
                    (DefId::Variant(v), Namespace::Values) => VisDef::Ctor(CtorOf::Variant(v)),
                    _ => VisDef::Def(def),
                };
                if self.hir.modules[def.parent_module(self.hir)].krate == self.krate {
                    let priv_vis = self.private_vis(&parent, &entry);
                    self.update_def(def, entry.binding.vis, &parent, priv_vis);
                }
            }
        }
    }

    /// The best binding of each name `scope` binds in each namespace: the
    /// item or single import, else the first glob import.
    fn bindings(&self, scope: Scope) -> Vec<Entry> {
        let hir = self.hir;
        let mut entries = Vec::new();
        match scope {
            Scope::Module(m) => {
                let module_scope = &self.res.scopes[m];
                for ns in Namespace::ALL {
                    for (name, bindings) in module_scope.iter(ns) {
                        if let Some(binding) = bindings.explicit.or(bindings.globs.first().copied())
                        {
                            entries.push(Entry {
                                ns,
                                name: DeclName::Named(name.clone()),
                                binding,
                            });
                        }
                    }
                }
                for &binding in &module_scope.unnamed_traits {
                    let ScopeDef::Def(def) = binding.def else {
                        continue;
                    };
                    entries.push(Entry {
                        ns: Namespace::Types,
                        name: DeclName::Unnamed(def),
                        binding,
                    });
                }
            }
            Scope::Enum(e) => {
                let vis = self.res.def_visibilities[&DefId::Enum(e)];
                for &variant in &hir.enums[e].variants {
                    let data = &hir.variants[variant];
                    let binding = item_binding(DefId::Variant(variant), vis);
                    let name = DeclName::Named(data.name.clone());
                    entries.push(Entry {
                        ns: Namespace::Types,
                        name: name.clone(),
                        binding,
                    });
                    if !matches!(data.fields, Fields::Record(_)) {
                        entries.push(Entry {
                            ns: Namespace::Values,
                            name,
                            binding,
                        });
                    }
                }
            }
            Scope::Trait(t) => {
                let vis = self.res.def_visibilities[&DefId::Trait(t)];
                for &item in &hir.traits[t].items {
                    let (ns, name) = match item {
                        AssocItem::Fn(f) => (Namespace::Values, Some(&hir.functions[f].name)),
                        AssocItem::Const(c) => (Namespace::Values, hir.consts[c].name.as_ref()),
                        AssocItem::TypeAlias(a) => {
                            (Namespace::Types, Some(&hir.type_aliases[a].name))
                        }
                    };
                    if let Some(name) = name {
                        entries.push(Entry {
                            ns,
                            name: DeclName::Named(name.clone()),
                            binding: item_binding(assoc_def(item), vis),
                        });
                    }
                }
            }
        }
        entries
    }

    /// The binding an import binding re-exports: what a single import
    /// resolved to, or the binding of the same name a glob import found in
    /// its module or enum.
    fn source(&self, entry: &Entry) -> Entry {
        let hir = self.hir;
        match entry.binding.source {
            BindingSource::Item => unreachable!("an item binding re-exports nothing"),
            BindingSource::Import(id) => {
                let binding = self.res.import_sources[&(id, entry.ns)];
                let name = match hir.imports[id].path.segments.last() {
                    Some((name, _)) => DeclName::Named(name.clone()),
                    // `use crate as name;` and the like import a module,
                    // which binds no name where it is.
                    None => entry.name.clone(),
                };
                Entry {
                    ns: entry.ns,
                    name,
                    binding,
                }
            }
            BindingSource::Glob(id) => {
                let binding = match self.res.glob_sources[&id] {
                    GlobSource::Module(source) => {
                        let scope = &self.res.scopes[source];
                        match &entry.name {
                            DeclName::Named(name) => {
                                let bindings = scope
                                    .get(entry.ns, name)
                                    .expect("a glob import binds names its source has");
                                (bindings.explicit.iter().chain(&bindings.globs))
                                    .find(|b| b.def == entry.binding.def)
                                    .copied()
                            }
                            DeclName::Unnamed(_) => (scope.unnamed_traits.iter())
                                .find(|b| b.def == entry.binding.def)
                                .copied(),
                        }
                    }
                    GlobSource::Enum(e) => {
                        let vis = self.res.def_visibilities[&DefId::Enum(e)];
                        match entry.binding.def {
                            ScopeDef::Def(def) => Some(item_binding(def, vis)),
                            ScopeDef::PrimTy(_) => None,
                        }
                    }
                };
                Entry {
                    ns: entry.ns,
                    name: entry.name.clone(),
                    binding: binding.expect("a glob import's binding comes from its source"),
                }
            }
        }
    }

    /// The private visibility of `entry`'s binding: the module's being
    /// visited for the first link, then that of the module the binding
    /// is in (rustc's `private_vis_decl`).
    fn private_vis(&self, parent: &ParentId, entry: &Entry) -> Visibility {
        match parent {
            ParentId::Def(_) => self.current_private_vis,
            ParentId::Import(..) => Visibility::Restricted(match entry.binding.source {
                BindingSource::Import(id) | BindingSource::Glob(id) => self.hir.imports[id].module,
                BindingSource::Item => match entry.binding.def {
                    ScopeDef::Def(def) => VisDef::Def(def).parent_module(self.hir),
                    ScopeDef::PrimTy(_) => self.res.crate_roots[self.krate],
                },
            }),
        }
    }

    fn effective_vis_or_private(&mut self, parent: &ParentId) -> EffectiveVisibility {
        // Private entries only cache; adding them changes nothing.
        let hir = self.hir;
        match parent {
            ParentId::Def(def) => *self
                .defs
                .effective_vis_or_private(*def, || Visibility::Restricted(def.parent_module(hir))),
            ParentId::Import(decl, _) => {
                let module = hir.imports[decl.import].module;
                *self
                    .imports
                    .effective_vis_or_private(decl.clone(), || Visibility::Restricted(module))
            }
        }
    }

    /// Whether updating can change anything: every effective visibility is
    /// at least the private one, so if the parent's or the nominal
    /// visibility is the private one, there is nothing to raise.
    fn may_update(&self, nominal_vis: Visibility, parent: &ParentId, priv_vis: Visibility) -> bool {
        let parent_vis = match parent {
            ParentId::Def(def) => def.visibility(self.hir, self.res),
            ParentId::Import(_, vis) => *vis,
        };
        nominal_vis != priv_vis && parent_vis != priv_vis
    }

    fn update_import(
        &mut self,
        decl: &ImportDecl,
        nominal_vis: Visibility,
        parent: &ParentId,
        priv_vis: Visibility,
    ) {
        if !self.may_update(nominal_vis, parent, priv_vis) {
            return;
        }
        let inherited = self.effective_vis_or_private(parent);
        self.changed |= self.imports.update(
            decl.clone(),
            Some(nominal_vis),
            priv_vis,
            inherited,
            parent.level(),
            self.hir,
        );
    }

    fn update_def(
        &mut self,
        def: VisDef,
        nominal_vis: Visibility,
        parent: &ParentId,
        priv_vis: Visibility,
    ) {
        if !self.may_update(nominal_vis, parent, priv_vis) {
            return;
        }
        let inherited = self.effective_vis_or_private(parent);
        self.changed |= self.defs.update(
            def,
            Some(nominal_vis),
            priv_vis,
            inherited,
            parent.level(),
            self.hir,
        );
    }

    fn update_field(&mut self, field: VisDef, parent: VisDef) {
        let nominal_vis = field.visibility(self.hir, self.res);
        let priv_vis = self.current_private_vis;
        self.update_def(field, nominal_vis, &ParentId::Def(parent), priv_vis);
    }
}

fn item_binding(def: DefId, vis: Visibility) -> Binding {
    Binding {
        def: ScopeDef::Def(def),
        vis,
        source: BindingSource::Item,
    }
}

fn field_count(fields: &Fields) -> usize {
    match fields {
        Fields::Record(fields) | Fields::Tuple(fields) => fields.len(),
        Fields::Unit => 0,
    }
}
