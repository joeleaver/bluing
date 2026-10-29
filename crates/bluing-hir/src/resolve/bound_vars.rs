//! What rustc's `resolve_bound_vars` decides about lifetimes once paths are
//! resolved: which lifetime parameters of a function are late-bound (bound
//! by its signature rather than generic parameters, rustc's
//! `is_late_bound_map`), and the fresh lifetime parameters an impl header's
//! elided lifetimes make (rustc's `'_` parameters of the impl).

use std::collections::BTreeSet;

use bluing_base::TextRange;

use crate::hir::{
    GenericArg, GenericParam, GenericParamKind, GenericParams, Hir, LifetimeRef, Path,
    SelfParamKind, TypeBound, TypeRef, TypeRefKind, WherePredicate,
};
use crate::resolve::{LifetimeRes, Res, Resolutions};
use crate::{DefId, FnId, GenericOwner, GenericParamId, ImplId, Name, TypeAliasId};

/// Fills [`Hir::late_bound`] and appends to each impl's generics the fresh
/// lifetime parameters its header's elided lifetimes stand for.
pub(crate) fn resolve_bound_vars(hir: &mut Hir, resolutions: &Resolutions) {
    let mut late_bound = BTreeSet::new();
    for (id, _) in hir.functions.iter() {
        late_bound.extend(late_bound_params(hir, resolutions, id));
    }
    hir.late_bound = late_bound;
    let impls: Vec<ImplId> = hir.impls.iter().map(|(id, _)| id).collect();
    for id in impls {
        let fresh = impl_elided_lifetimes(hir, resolutions, id);
        let imp = &mut hir.impls[id];
        imp.elided_in_trait_ref = fresh.trait_ref;
        for range in fresh.ranges {
            imp.generics.params.push(GenericParam {
                name: Name::new("'_"),
                range,
                kind: GenericParamKind::Lifetime {
                    bounds: Vec::new(),
                    elided: true,
                },
            });
        }
    }
}

/// rustc's `is_late_bound_map`: the lifetime parameters of a function that
/// appear in its inputs (outside projections), do not appear in its where
/// clauses or bounds, and are not only in its output.
fn late_bound_params(hir: &Hir, res: &Resolutions, id: FnId) -> Vec<GenericParamId> {
    let f = &hir.functions[id];
    let owner = GenericOwner::Fn(id);
    let mut constrained = Collector::new(hir, res, owner);
    if let Some(param) = &f.self_param {
        match &param.kind {
            SelfParamKind::Value { .. } => {}
            SelfParamKind::Ref { lifetime, .. } => {
                if let Some(lifetime) = lifetime {
                    constrained.lifetime(lifetime);
                }
            }
            SelfParamKind::Typed { ty, .. } => constrained.constrained_ty(ty),
        }
    }
    for param in &f.params {
        constrained.constrained_ty(&param.ty);
    }
    let mut in_output = Collector::new(hir, res, owner);
    if let Some(ret) = &f.ret {
        in_output.all_ty(ret);
    }
    let mut in_where = Collector::new(hir, res, owner);
    in_where.all_generics(&f.generics);
    f.generics
        .params
        .iter()
        .enumerate()
        .filter(|(_, param)| matches!(param.kind, GenericParamKind::Lifetime { .. }))
        .map(|(index, _)| GenericParamId {
            owner,
            index: index as u32,
        })
        .filter(|param| !in_where.regions.contains(param))
        .filter(|param| constrained.regions.contains(param) || !in_output.regions.contains(param))
        .collect()
}

/// Collects the parameters of `owner` that a part of its signature names:
/// all its lifetimes (rustc's `AllCollector`), or the lifetimes and types
/// it constrains (`ConstrainedCollector`).
struct Collector<'a> {
    hir: &'a Hir,
    res: &'a Resolutions,
    owner: GenericOwner,
    /// The parameters found.
    regions: BTreeSet<GenericParamId>,
}

impl<'a> Collector<'a> {
    fn new(hir: &'a Hir, res: &'a Resolutions, owner: GenericOwner) -> Self {
        Collector {
            hir,
            res,
            owner,
            regions: BTreeSet::new(),
        }
    }

    fn lifetime(&mut self, lifetime: &LifetimeRef) {
        if let Some(LifetimeRes::Param(id)) = self.res.lifetime(lifetime.id)
            && id.owner == self.owner
        {
            self.regions.insert(id);
        }
    }

    /// Every lifetime in `ty`.
    fn all_ty(&mut self, ty: &TypeRef) {
        walk_ty(ty, &mut |item| match item {
            Walked::Lifetime(lifetime) => {
                self.lifetime(lifetime);
                true
            }
            Walked::Path(path) => {
                walk_path(path, &mut |item| {
                    if let Walked::Lifetime(lifetime) = item {
                        self.lifetime(lifetime);
                    }
                });
                false
            }
        });
    }

    fn all_bound(&mut self, bound: &TypeBound) {
        match bound {
            TypeBound::Trait { path, .. } => walk_path(path, &mut |item| {
                if let Walked::Lifetime(lifetime) = item {
                    self.lifetime(lifetime);
                }
            }),
            TypeBound::Lifetime(lifetime) => self.lifetime(lifetime),
            TypeBound::Error => {}
        }
    }

    /// Every lifetime in the bounds and where clauses of `generics`
    /// (rustc's `visit_generics`).
    fn all_generics(&mut self, generics: &GenericParams) {
        for (index, param) in generics.params.iter().enumerate() {
            match &param.kind {
                GenericParamKind::Lifetime { bounds, .. } => {
                    if !bounds.is_empty() {
                        // `'a: 'b` is the where clause `'a: 'b`.
                        self.regions.insert(GenericParamId {
                            owner: self.owner,
                            index: index as u32,
                        });
                    }
                    for bound in bounds {
                        self.lifetime(bound);
                    }
                }
                GenericParamKind::Type { bounds, default } => {
                    for bound in bounds {
                        self.all_bound(bound);
                    }
                    if let Some(default) = default {
                        self.all_ty(default);
                    }
                }
                GenericParamKind::Const { ty, .. } => self.all_ty(ty),
            }
        }
        for predicate in &generics.where_predicates {
            match predicate {
                WherePredicate::Type { ty, bounds } => {
                    self.all_ty(ty);
                    for bound in bounds {
                        self.all_bound(bound);
                    }
                }
                WherePredicate::Lifetime { lifetime, bounds } => {
                    self.lifetime(lifetime);
                    for bound in bounds {
                        self.lifetime(bound);
                    }
                }
            }
        }
    }

    /// The lifetimes `ty` constrains: not those only in the arguments of
    /// associated type projections, and in a type alias's arguments only
    /// those the alias's type constrains.
    fn constrained_ty(&mut self, ty: &TypeRef) {
        walk_ty(ty, &mut |item| match item {
            Walked::Lifetime(lifetime) => {
                self.lifetime(lifetime);
                true
            }
            Walked::Path(path) => {
                self.constrained_path(path);
                false
            }
        });
    }

    fn constrained_path(&mut self, path: &Path) {
        // `<T as Trait>::Item` and `T::Item` constrain nothing.
        if path.qself.is_some() {
            return;
        }
        let Some(res) = self.res.path(path.id) else {
            return;
        };
        if res.unresolved_segments > 0 {
            return;
        }
        if let Res::GenericParam(id) = res.base
            && id.owner == self.owner
        {
            self.regions.insert(id);
        }
        let Some(last) = path.segments.last() else {
            return;
        };
        let Some(args) = &last.args else {
            return;
        };
        let constrained = match res.base {
            Res::Def(DefId::TypeAlias(alias)) => {
                Some(alias_constrained_params(self.hir, self.res, alias))
            }
            _ => None,
        };
        let mut lifetimes = 0;
        let mut others = 0;
        for arg in &args.args {
            // The alias's own parameters: lifetimes first, then the rest.
            let is_constrained = |position: usize| {
                constrained
                    .as_ref()
                    .is_none_or(|constrained| constrained.get(position).copied().unwrap_or(false))
            };
            match arg {
                GenericArg::Lifetime(lifetime) => {
                    if is_constrained(alias_position(self.hir, &res.base, true, lifetimes)) {
                        self.lifetime(lifetime);
                    }
                    lifetimes += 1;
                }
                GenericArg::Type(ty) => {
                    if is_constrained(alias_position(self.hir, &res.base, false, others)) {
                        self.constrained_ty(ty);
                    }
                    others += 1;
                }
                GenericArg::Const(_) => others += 1,
            }
        }
        for binding in &args.bindings {
            if let crate::hir::AssocBindingValue::Type(ty) = &binding.value {
                self.constrained_ty(ty);
            }
        }
    }
}

/// The position among an alias's own parameters of its `nth` lifetime
/// parameter (`lifetime`) or `nth` other parameter.
fn alias_position(hir: &Hir, base: &Res, lifetime: bool, nth: usize) -> usize {
    let Res::Def(DefId::TypeAlias(alias)) = base else {
        return 0;
    };
    hir.type_aliases[*alias]
        .generics
        .params
        .iter()
        .enumerate()
        .filter(|(_, param)| matches!(param.kind, GenericParamKind::Lifetime { .. }) == lifetime)
        .nth(nth)
        .map_or(usize::MAX, |(position, _)| position)
}

/// Which of an alias's own parameters its type constrains (rustc's
/// `ConstrainedCollectorPostHirTyLowering` over `type_of`): those it
/// names outside projections, looking through the aliases it names.
fn alias_constrained_params(hir: &Hir, res: &Resolutions, alias: TypeAliasId) -> Vec<bool> {
    let owner = GenericOwner::TypeAlias(alias);
    let mut constrained = vec![false; hir.type_aliases[alias].generics.params.len()];
    if let Some(ty) = &hir.type_aliases[alias].ty {
        let mut collector = Collector::new(hir, res, owner);
        collector.constrained_ty(ty);
        for id in collector.regions {
            constrained[id.index as usize] = true;
        }
    }
    constrained
}

/// The elided lifetimes of an impl header, each a fresh lifetime
/// parameter of the impl: those of the trait reference first, then those
/// of the self type, in order, as rustc's resolution makes them.
struct ImplElided {
    /// How many are in the trait reference.
    trait_ref: u32,
    /// Where each is.
    ranges: Vec<TextRange>,
}

fn impl_elided_lifetimes(hir: &Hir, res: &Resolutions, id: ImplId) -> ImplElided {
    let imp = &hir.impls[id];
    let mut counter = ElidedCounter {
        hir,
        res,
        ranges: Vec::new(),
    };
    if let Some(trait_ref) = &imp.trait_ref
        && let Some(path_res) = res.path(trait_ref.id)
        && let Res::Def(DefId::Trait(trait_id)) = path_res.base
        && let Some(last) = trait_ref.segments.last()
    {
        let params = &hir.traits[trait_id].generics;
        counter.args(params, last.args.as_ref(), last.range);
    }
    let trait_ref = counter.ranges.len() as u32;
    counter.ty(&imp.self_ty);
    ImplElided {
        trait_ref,
        ranges: counter.ranges,
    }
}

/// Finds the lifetimes a type in an impl header leaves elided, where
/// lowering it gives each a fresh parameter (`bluing_ty`'s
/// `RegionMode::Fresh`): a reference without a lifetime, `'_`, and the
/// lifetime arguments a path to a type or trait leaves out.
struct ElidedCounter<'a> {
    hir: &'a Hir,
    res: &'a Resolutions,
    ranges: Vec<TextRange>,
}

impl ElidedCounter<'_> {
    fn lifetime(&mut self, lifetime: &LifetimeRef) {
        if self.res.lifetime(lifetime.id) == Some(LifetimeRes::Anonymous) {
            self.ranges.push(lifetime.range);
        }
    }

    fn ty(&mut self, ty: &TypeRef) {
        match &ty.kind {
            TypeRefKind::Path(path) => self.path(path),
            TypeRefKind::Reference {
                lifetime, inner, ..
            } => {
                match lifetime {
                    Some(lifetime) => self.lifetime(lifetime),
                    None => self.ranges.push(ty.range),
                }
                self.ty(inner);
            }
            TypeRefKind::RawPtr { inner, .. } | TypeRefKind::Slice(inner) => self.ty(inner),
            TypeRefKind::Array { elem, .. } => self.ty(elem),
            TypeRefKind::Tuple(tys) => {
                for ty in tys {
                    self.ty(ty);
                }
            }
            // A function pointer is an elision scope of its own.
            TypeRefKind::FnPtr { .. }
            | TypeRefKind::ImplTrait(_)
            | TypeRefKind::DynTrait(_)
            | TypeRefKind::Never
            | TypeRefKind::Infer
            | TypeRefKind::Error => {}
        }
    }

    fn path(&mut self, path: &Path) {
        let Some(path_res) = self.res.path(path.id) else {
            return;
        };
        let Some(last) = path.segments.last() else {
            return;
        };
        if path_res.unresolved_segments > 0 {
            // An associated type: of a qualified path's trait, or of a
            // parameter or `Self` through its bounds.
            if path_res.unresolved_segments == 1
                && last.args.is_none()
                && path_res.base == Res::QualifiedSelf
                && let Some(qself) = &path.qself
            {
                self.ty(&qself.ty);
                if let Some(trait_path) = &qself.trait_ref
                    && let Some(trait_res) = self.res.path(trait_path.id)
                    && let Res::Def(DefId::Trait(trait_id)) = trait_res.base
                    && let Some(trait_last) = trait_path.segments.last()
                {
                    let params = &self.hir.traits[trait_id].generics;
                    self.args(params, trait_last.args.as_ref(), trait_last.range);
                }
            }
            return;
        }
        let params = match path_res.base {
            Res::Def(DefId::Struct(id)) => &self.hir.structs[id].generics,
            Res::Def(DefId::Enum(id)) => &self.hir.enums[id].generics,
            Res::Def(DefId::TypeAlias(id)) => &self.hir.type_aliases[id].generics,
            _ => return,
        };
        self.args(params, last.args.as_ref(), last.range);
    }

    /// The arguments of a path to an item with `params`, as
    /// `TyCx::generic_args` lowers them.
    fn args(
        &mut self,
        params: &GenericParams,
        args: Option<&crate::hir::GenericArgs>,
        range: TextRange,
    ) {
        let lifetime_params = (params.params.iter())
            .filter(|param| matches!(param.kind, GenericParamKind::Lifetime { .. }))
            .count();
        let other_params: Vec<&GenericParam> = (params.params.iter())
            .filter(|param| !matches!(param.kind, GenericParamKind::Lifetime { .. }))
            .collect();
        let mut lifetimes = Vec::new();
        let mut others = Vec::new();
        if let Some(args) = args {
            for arg in &args.args {
                match arg {
                    GenericArg::Lifetime(_) if !others.is_empty() => {}
                    GenericArg::Lifetime(lifetime) => lifetimes.push(lifetime),
                    other => others.push(other),
                }
            }
        }
        if lifetimes.is_empty() {
            self.ranges
                .extend(std::iter::repeat_n(range, lifetime_params));
        } else if lifetimes.len() == lifetime_params {
            for lifetime in lifetimes {
                self.lifetime(lifetime);
            }
        }
        for (param, arg) in other_params.iter().zip(others) {
            if let (GenericParamKind::Type { .. }, GenericArg::Type(ty)) = (&param.kind, arg) {
                self.ty(ty);
            }
        }
    }
}

/// What [`walk_ty`] meets.
enum Walked<'t> {
    Lifetime(&'t LifetimeRef),
    /// A path, whose contents are walked only if the callback says so.
    Path(&'t Path),
}

/// Visits the lifetimes and paths of `ty`, in order.
fn walk_ty<'t>(ty: &'t TypeRef, f: &mut dyn FnMut(Walked<'t>) -> bool) {
    match &ty.kind {
        TypeRefKind::Path(path) => {
            if f(Walked::Path(path)) {
                walk_path(path, &mut |item| {
                    f(item);
                });
            }
        }
        TypeRefKind::Reference {
            lifetime, inner, ..
        } => {
            if let Some(lifetime) = lifetime {
                f(Walked::Lifetime(lifetime));
            }
            walk_ty(inner, f);
        }
        TypeRefKind::RawPtr { inner, .. } | TypeRefKind::Slice(inner) => walk_ty(inner, f),
        TypeRefKind::Array { elem, .. } => walk_ty(elem, f),
        TypeRefKind::Tuple(tys) => {
            for ty in tys {
                walk_ty(ty, f);
            }
        }
        TypeRefKind::FnPtr { params, ret, .. } => {
            for ty in params {
                walk_ty(ty, f);
            }
            walk_ty(ret, f);
        }
        TypeRefKind::ImplTrait(bounds) | TypeRefKind::DynTrait(bounds) => {
            for bound in bounds {
                match bound {
                    TypeBound::Trait { path, .. } => {
                        if f(Walked::Path(path)) {
                            walk_path(path, &mut |item| {
                                f(item);
                            });
                        }
                    }
                    TypeBound::Lifetime(lifetime) => {
                        f(Walked::Lifetime(lifetime));
                    }
                    TypeBound::Error => {}
                }
            }
        }
        TypeRefKind::Never | TypeRefKind::Infer | TypeRefKind::Error => {}
    }
}

/// Visits everything in `path`: its qualified self type and trait, and
/// the arguments of every segment.
fn walk_path<'t>(path: &'t Path, f: &mut dyn FnMut(Walked<'t>)) {
    let mut inner = |item: Walked<'t>| {
        f(item);
        true
    };
    if let Some(qself) = &path.qself {
        walk_ty(&qself.ty, &mut inner);
        if let Some(trait_ref) = &qself.trait_ref {
            walk_path(trait_ref, f);
        }
    }
    for segment in &path.segments {
        let Some(args) = &segment.args else { continue };
        for arg in &args.args {
            match arg {
                GenericArg::Type(ty) => walk_ty(ty, &mut |item| {
                    f(item);
                    true
                }),
                GenericArg::Lifetime(lifetime) => f(Walked::Lifetime(lifetime)),
                GenericArg::Const(_) => {}
            }
        }
        for binding in &args.bindings {
            match &binding.value {
                crate::hir::AssocBindingValue::Type(ty) => walk_ty(ty, &mut |item| {
                    f(item);
                    true
                }),
                crate::hir::AssocBindingValue::Bounds(bounds) => {
                    for bound in bounds {
                        match bound {
                            TypeBound::Trait { path, .. } => walk_path(path, f),
                            TypeBound::Lifetime(lifetime) => f(Walked::Lifetime(lifetime)),
                            TypeBound::Error => {}
                        }
                    }
                }
            }
        }
    }
}
