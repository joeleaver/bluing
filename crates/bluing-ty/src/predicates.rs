//! Bounds and where clauses, lowered to predicates: what must hold for an
//! item to be used. Type parameters are `Sized` unless relaxed with
//! `?Sized`; a trait's supertraits, and the bounds of its associated types,
//! are predicates on its `Self`.

use bluing_base::{Code, TextRange};
use bluing_hir::hir::{
    AssocBindingValue, AssocItem, GenericArgs, GenericParamKind, Path, TypeBound, TypeRefKind,
    WherePredicate,
};
use bluing_hir::resolve::Res;
use bluing_hir::{DefId, GenericOwner, Name, TraitId};

use crate::TyCx;
use crate::coherence::TraitRef;
use crate::fold::{fold_substs, subst, subst_substs};
use crate::generics::{generics_of, hir_params, parent};
use crate::lower::{LowerCtx, RegionMode};
use crate::ty::{AliasTy, GenericArg, ParamIndex, Substs, Ty, TyKind};

/// Something that must hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Predicate {
    /// `T: Trait<..>`
    Trait(TraitRef),
    /// `<T as Trait>::Item == U`, from `T: Trait<Item = U>`.
    Projection(Projection),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Projection {
    pub alias: AliasTy,
    pub ty: Ty,
}

/// A predicate and where it was written, in its owner's file.
#[derive(Clone, Copy, Debug)]
pub struct Clause {
    pub predicate: Predicate,
    pub range: TextRange,
}

impl Predicate {
    /// The predicate with `substs` substituted for the parameters it
    /// mentions.
    pub fn subst(self, cx: &mut TyCx<'_>, substs: Substs) -> Predicate {
        match self {
            Predicate::Trait(trait_ref) => Predicate::Trait(TraitRef {
                trait_id: trait_ref.trait_id,
                substs: subst_substs(&mut cx.interner, trait_ref.substs, substs),
            }),
            Predicate::Projection(projection) => Predicate::Projection(Projection {
                alias: AliasTy {
                    item: projection.alias.item,
                    substs: subst_substs(&mut cx.interner, projection.alias.substs, substs),
                },
                ty: subst(&mut cx.interner, projection.ty, substs),
            }),
        }
    }

    /// The predicate with every lifetime erased.
    pub fn erase_regions(self, cx: &mut TyCx<'_>) -> Predicate {
        let mut erase = crate::fold::EraseRegions(&mut cx.interner);
        match self {
            Predicate::Trait(trait_ref) => Predicate::Trait(TraitRef {
                trait_id: trait_ref.trait_id,
                substs: fold_substs(&mut erase, trait_ref.substs),
            }),
            Predicate::Projection(projection) => Predicate::Projection(Projection {
                alias: AliasTy {
                    item: projection.alias.item,
                    substs: fold_substs(&mut erase, projection.alias.substs),
                },
                ty: crate::fold::TyFolder::fold_ty(&mut erase, projection.ty),
            }),
        }
    }
}

impl TyCx<'_> {
    /// The trait a lang item names, if the standard library defines it.
    pub fn lang_trait(&self, name: &str) -> Option<TraitId> {
        match self.hir.lang_items.get(&Name::new(name)) {
            Some(DefId::Trait(id)) => Some(*id),
            _ => None,
        }
    }

    /// The predicates an item states itself, without its parent's. Asked
    /// for while they are being lowered (a cycle, such as a supertrait that
    /// names an associated type of the trait itself), there are none.
    pub fn own_predicates(&mut self, owner: GenericOwner) -> Vec<Clause> {
        if let Some(clauses) = self.items.predicates.get(&owner) {
            return clauses.clone();
        }
        if !self.predicates_in_progress.insert(owner) {
            return Vec::new();
        }
        let clauses = self.lower_predicates(owner);
        self.predicates_in_progress.remove(&owner);
        self.items.predicates.insert(owner, clauses.clone());
        clauses
    }

    /// The predicates of an item and of the items it is inside (an impl or
    /// trait), outermost first. Items inside a trait may also assume
    /// `Self: Trait`.
    pub fn predicates_with_parents(&mut self, owner: GenericOwner) -> Vec<Clause> {
        let mut clauses = match parent(self.hir, owner) {
            Some(parent) => self.predicates_with_parents(parent),
            None => Vec::new(),
        };
        if let GenericOwner::Trait(id) = owner {
            let substs = self.identity_substs(owner);
            clauses.push(Clause {
                predicate: Predicate::Trait(TraitRef {
                    trait_id: id,
                    substs,
                }),
                range: self.hir.traits[id].loc.range,
            });
        }
        clauses.extend(self.own_predicates(owner));
        clauses
    }

    /// What `Self: Trait` implies, in terms of the trait's parameters:
    /// supertraits and other bounds on `Self`, and the bounds of the
    /// trait's associated types.
    pub fn implied_predicates(&mut self, id: TraitId) -> Vec<Predicate> {
        let clauses = self.own_predicates(GenericOwner::Trait(id));
        clauses
            .into_iter()
            .map(|clause| clause.predicate)
            .filter(|predicate| {
                let self_ty = match predicate {
                    Predicate::Trait(trait_ref) => self.trait_self_ty(*trait_ref),
                    Predicate::Projection(projection) => self.alias_self_ty(projection.alias),
                };
                self.is_trait_self(self_ty)
            })
            .collect()
    }

    /// Whether `ty` is a trait's `Self`, or one of its associated types
    /// (`Self::Item`, `<Self::Item as Other>::Output`, ...).
    fn is_trait_self(&mut self, ty: Ty) -> bool {
        match *self.interner.kind(ty) {
            TyKind::Param(ParamIndex(0)) => true,
            TyKind::Alias(alias) => {
                let self_ty = self.alias_self_ty(alias);
                self.is_trait_self(self_ty)
            }
            _ => false,
        }
    }

    /// The supertraits of a trait, as trait references on its `Self`.
    pub fn super_traits(&mut self, id: TraitId) -> Vec<TraitRef> {
        self.implied_predicates(id)
            .into_iter()
            .filter_map(|predicate| match predicate {
                Predicate::Trait(trait_ref) => Some(trait_ref),
                Predicate::Projection(_) => None,
            })
            .filter(|trait_ref| {
                let self_ty = self.trait_self_ty(*trait_ref);
                matches!(self.interner.kind(self_ty), TyKind::Param(ParamIndex(0)))
            })
            .collect()
    }

    /// `predicates` with everything they imply, transitively.
    pub fn elaborate(&mut self, predicates: Vec<Predicate>) -> Vec<Predicate> {
        let mut all = Vec::new();
        let mut stack = predicates;
        stack.reverse();
        while let Some(predicate) = stack.pop() {
            if all.contains(&predicate) {
                continue;
            }
            all.push(predicate);
            if let Predicate::Trait(trait_ref) = predicate {
                for implied in self.implied_predicates(trait_ref.trait_id) {
                    stack.push(implied.subst(self, trait_ref.substs));
                }
            }
        }
        all
    }

    /// `trait_refs` with every trait reference they imply, transitively.
    pub fn elaborate_traits(&mut self, trait_refs: Vec<TraitRef>) -> Vec<TraitRef> {
        let predicates = trait_refs.into_iter().map(Predicate::Trait).collect();
        self.elaborate(predicates)
            .into_iter()
            .filter_map(|predicate| match predicate {
                Predicate::Trait(trait_ref) => Some(trait_ref),
                Predicate::Projection(_) => None,
            })
            .collect()
    }

    pub fn trait_self_ty(&mut self, trait_ref: TraitRef) -> Ty {
        match self.interner.args(trait_ref.substs).first() {
            Some(GenericArg::Ty(ty)) => *ty,
            _ => self.interner.error(),
        }
    }

    pub fn alias_self_ty(&mut self, alias: AliasTy) -> Ty {
        match self.interner.args(alias.substs).first() {
            Some(GenericArg::Ty(ty)) => *ty,
            _ => self.interner.error(),
        }
    }

    /// The trait an associated type belongs to, with the alias's arguments.
    pub fn alias_trait_ref(&self, alias: AliasTy) -> TraitRef {
        let trait_id = match self.hir.type_aliases[alias.item].container {
            bluing_hir::hir::Container::Trait(id) => id,
            _ => unreachable!("only associated types of traits are aliases"),
        };
        TraitRef {
            trait_id,
            substs: alias.substs,
        }
    }

    /// The associated type named `name` declared in the trait itself.
    pub fn trait_assoc_type(&self, id: TraitId, name: &Name) -> Option<bluing_hir::TypeAliasId> {
        self.hir.traits[id]
            .items
            .iter()
            .find_map(|&item| match item {
                AssocItem::TypeAlias(alias) if self.hir.type_aliases[alias].name == *name => {
                    Some(alias)
                }
                _ => None,
            })
    }

    fn lower_predicates(&mut self, owner: GenericOwner) -> Vec<Clause> {
        let hir = self.hir;
        let generics = generics_of(hir, owner);
        let file = self.owner_file(owner);
        let params = hir_params(hir, owner);
        let mut cx = self.signature_ctx(file, &generics, RegionMode::Forbidden, "bounds");
        cx.self_ty = self.owner_self_ty(owner);
        let mut clauses = Vec::new();
        // Whether each own type parameter is relaxed with `?Sized`.
        let mut relaxed: Vec<Option<TextRange>> = vec![None; params.params.len()];
        for (local, param) in params.params.iter().enumerate() {
            let GenericParamKind::Type { bounds, .. } = &param.kind else {
                continue;
            };
            let self_ty = self
                .interner
                .intern(TyKind::Param(ParamIndex(generics.own_start + local as u32)));
            for bound in bounds {
                self.lower_bound(
                    &mut cx,
                    self_ty,
                    bound,
                    Some(&mut relaxed[local]),
                    &mut clauses,
                );
            }
        }
        for predicate in &params.where_predicates {
            let WherePredicate::Type { ty, bounds } = predicate else {
                continue;
            };
            let self_ty = self.lower_ty(&mut cx, ty);
            // `T: ?Sized` is only allowed for the item's own parameters.
            let own_param = match &ty.kind {
                TypeRefKind::Path(path) => match cx.paths.path(path) {
                    Some(res) if res.unresolved_segments == 0 => match res.base {
                        Res::GenericParam(id) if id.owner == owner => Some(id.index as usize),
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            };
            for bound in bounds {
                let slot = own_param.map(|local| &mut relaxed[local]);
                self.lower_bound(&mut cx, self_ty, bound, slot, &mut clauses);
            }
        }
        if let GenericOwner::Trait(id) = owner {
            let self_ty = self.interner.intern(TyKind::Param(ParamIndex(0)));
            for bound in &hir.traits[id].supertraits {
                self.lower_bound(&mut cx, self_ty, bound, None, &mut clauses);
            }
            self.lower_item_bounds(&mut cx, id, &mut clauses);
        }
        if let Some(sized) = self.lang_trait("sized") {
            for (local, param) in params.params.iter().enumerate() {
                if !matches!(param.kind, GenericParamKind::Type { .. }) || relaxed[local].is_some()
                {
                    continue;
                }
                let self_ty = self
                    .interner
                    .intern(TyKind::Param(ParamIndex(generics.own_start + local as u32)));
                let substs = self.interner.substs(vec![GenericArg::Ty(self_ty)]);
                clauses.push(Clause {
                    predicate: Predicate::Trait(TraitRef {
                        trait_id: sized,
                        substs,
                    }),
                    range: param.range,
                });
            }
        }
        clauses
    }

    /// The bounds of a trait's associated types, `type Item: Bound;`, as
    /// predicates on `<Self as Trait>::Item`, which is `Sized` unless
    /// relaxed.
    fn lower_item_bounds(&mut self, cx: &mut LowerCtx<'_>, id: TraitId, clauses: &mut Vec<Clause>) {
        let hir = self.hir;
        let identity = self.identity_substs(GenericOwner::Trait(id));
        for &item in &hir.traits[id].items {
            let AssocItem::TypeAlias(alias_id) = item else {
                continue;
            };
            let alias = &hir.type_aliases[alias_id];
            let alias_ty = self.interner.intern(TyKind::Alias(AliasTy {
                item: alias_id,
                substs: identity,
            }));
            let mut relaxed = None;
            for bound in &alias.bounds {
                self.lower_bound(cx, alias_ty, bound, Some(&mut relaxed), clauses);
            }
            if relaxed.is_none()
                && let Some(sized) = self.lang_trait("sized")
            {
                let substs = self.interner.substs(vec![GenericArg::Ty(alias_ty)]);
                clauses.push(Clause {
                    predicate: Predicate::Trait(TraitRef {
                        trait_id: sized,
                        substs,
                    }),
                    range: alias.loc.range,
                });
            }
        }
    }

    /// Lowers one bound on `self_ty`. `relaxed` is where a `?Sized` bound
    /// is recorded, when one is allowed here.
    pub(crate) fn lower_bound(
        &mut self,
        cx: &mut LowerCtx<'_>,
        self_ty: Ty,
        bound: &TypeBound,
        relaxed: Option<&mut Option<TextRange>>,
        clauses: &mut Vec<Clause>,
    ) {
        let TypeBound::Trait { path, maybe } = bound else {
            // Lifetime bounds are for borrow checking.
            return;
        };
        if *maybe {
            let is_sized = matches!(
                cx.paths.path(path).map(|res| res.base),
                Some(Res::Def(DefId::Trait(id))) if Some(id) == self.lang_trait("sized")
            );
            match relaxed {
                _ if !is_sized => {
                    let message = "bound modifier `?` can only be applied to `Sized`";
                    self.error(cx.file, path.range, Code::WrongKind, message);
                }
                None => {
                    let message = "this relaxed bound is not permitted here: `?Sized` only applies to the item's own type parameters";
                    self.error(cx.file, path.range, Code::WrongKind, message);
                }
                Some(Some(_)) => {
                    let message = "duplicate relaxed `Sized` bounds";
                    self.error(cx.file, path.range, Code::Duplicate, message);
                }
                Some(slot) => *slot = Some(path.range),
            }
            return;
        }
        let mut bindings = Vec::new();
        if let Some(trait_ref) = self.lower_trait_bound(cx, self_ty, path, Some(&mut bindings)) {
            clauses.push(Clause {
                predicate: Predicate::Trait(trait_ref),
                range: path.range,
            });
        }
        clauses.extend(bindings);
    }

    /// The trait reference a bound or impl header writes, with `self_ty` as
    /// its `Self`. `None` if the path does not name a trait (an error was
    /// reported) or uses what is not supported yet. In a bound, `bindings`
    /// receives what `Trait<Item = T>` and `Trait<Item: Bound>` add; an
    /// impl header (`None`) may not have them.
    pub fn lower_trait_bound(
        &mut self,
        cx: &mut LowerCtx<'_>,
        self_ty: Ty,
        path: &Path,
        bindings: Option<&mut Vec<Clause>>,
    ) -> Option<TraitRef> {
        let res = cx.paths.path(path)?;
        let Res::Def(DefId::Trait(trait_id)) = res.base else {
            return None;
        };
        if res.unresolved_segments > 0 {
            return None;
        }
        let (last, init) = path.segments.split_last()?;
        for segment in init.iter().filter(|segment| segment.args.is_some()) {
            let message = format!("generic arguments are not allowed on `{}`", segment.name);
            self.error(cx.file, segment.range, Code::GenericArgs, message);
        }
        if let Some(GenericArgs {
            parenthesized: true,
            ..
        }) = &last.args
        {
            let message = "parenthesized `Fn` trait bounds are not supported yet";
            self.error(cx.file, last.range, Code::NotYetSupported, message);
            return None;
        }
        // The arguments without their associated type bindings, which are
        // lowered once the trait reference is known.
        let (args, binding_list) = match (&last.args, &bindings) {
            (Some(args), Some(_)) if !args.bindings.is_empty() => (
                Some(GenericArgs {
                    args: args.args.clone(),
                    bindings: Vec::new(),
                    parenthesized: false,
                }),
                args.bindings.clone(),
            ),
            (args, _) => (args.clone(), Vec::new()),
        };
        let substs = self.generic_args(
            cx,
            GenericOwner::Trait(trait_id),
            args.as_ref(),
            last.range,
            vec![GenericArg::Ty(self_ty)],
        );
        let trait_ref = TraitRef { trait_id, substs };
        if let Some(clauses) = bindings {
            for binding in &binding_list {
                self.lower_binding(cx, trait_ref, binding, clauses);
            }
        }
        Some(trait_ref)
    }

    /// `Item = T` or `Item: Bound` in a bound on `trait_ref`, which may name
    /// an associated type of a supertrait.
    fn lower_binding(
        &mut self,
        cx: &mut LowerCtx<'_>,
        trait_ref: TraitRef,
        binding: &bluing_hir::hir::AssocBinding,
        clauses: &mut Vec<Clause>,
    ) {
        if binding.args.is_some() {
            let message = "generic associated types are not supported yet";
            self.error(cx.file, binding.range, Code::NotYetSupported, message);
            return;
        }
        let Some(alias) = self.find_assoc_type(trait_ref, &binding.name) else {
            let trait_name = &self.hir.traits[trait_ref.trait_id].name;
            let message = format!(
                "associated type `{}` not found for `{trait_name}`",
                binding.name
            );
            self.error(cx.file, binding.range, Code::Unresolved, message);
            return;
        };
        match &binding.value {
            AssocBindingValue::Type(ty) => {
                let ty = self.lower_ty(cx, ty);
                clauses.push(Clause {
                    predicate: Predicate::Projection(Projection { alias, ty }),
                    range: binding.range,
                });
            }
            AssocBindingValue::Bounds(bounds) => {
                let alias_ty = self.interner.intern(TyKind::Alias(alias));
                for bound in bounds {
                    self.lower_bound(cx, alias_ty, bound, None, clauses);
                }
            }
        }
    }

    /// The associated type `name` of `trait_ref`'s trait or one of its
    /// supertraits, for the corresponding arguments.
    pub fn find_assoc_type(&mut self, trait_ref: TraitRef, name: &Name) -> Option<AliasTy> {
        for candidate in self.elaborate_traits(vec![trait_ref]) {
            if let Some(item) = self.trait_assoc_type(candidate.trait_id, name) {
                return Some(AliasTy {
                    item,
                    substs: candidate.substs,
                });
            }
        }
        None
    }
}
