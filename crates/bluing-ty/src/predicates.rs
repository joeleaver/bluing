//! Bounds and where clauses, lowered to predicates: what must hold for an
//! item to be used. Type parameters are `Sized` unless relaxed with
//! `?Sized`, and a trait's supertraits are predicates on its `Self`.

use bluing_base::{Code, TextRange};
use bluing_hir::hir::{
    GenericArgs, GenericParamKind, Path, TypeBound, TypeRefKind, WherePredicate,
};
use bluing_hir::resolve::Res;
use bluing_hir::{DefId, GenericOwner, Name, TraitId};

use crate::TyCx;
use crate::coherence::TraitRef;
use crate::generics::{generics_of, hir_params, parent};
use crate::lower::{LowerCtx, RegionMode};
use crate::ty::{GenericArg, ParamIndex, Ty, TyKind};

/// Something that must hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Predicate {
    /// `T: Trait<..>`
    Trait(TraitRef),
}

/// A predicate and where it was written, in its owner's file.
#[derive(Clone, Copy, Debug)]
pub struct Clause {
    pub predicate: Predicate,
    pub range: TextRange,
}

impl TyCx<'_> {
    /// The trait a lang item names, if the standard library defines it.
    pub fn lang_trait(&self, name: &str) -> Option<TraitId> {
        match self.hir.lang_items.get(&Name::new(name)) {
            Some(DefId::Trait(id)) => Some(*id),
            _ => None,
        }
    }

    /// The predicates an item states itself, without its parent's.
    pub fn own_predicates(&mut self, owner: GenericOwner) -> Vec<Clause> {
        if let Some(clauses) = self.items.predicates.get(&owner) {
            return clauses.clone();
        }
        let clauses = self.lower_predicates(owner);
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

    /// The supertraits of a trait, as trait references on its `Self`.
    pub fn super_traits(&mut self, id: TraitId) -> Vec<TraitRef> {
        self.own_predicates(GenericOwner::Trait(id))
            .into_iter()
            .map(|clause| match clause.predicate {
                Predicate::Trait(trait_ref) => trait_ref,
            })
            .filter(|trait_ref| {
                let self_ty = self.trait_self_ty(*trait_ref);
                matches!(self.interner.kind(self_ty), TyKind::Param(ParamIndex(0)))
            })
            .collect()
    }

    /// `trait_refs` with every supertrait they imply, transitively.
    pub fn elaborate(&mut self, trait_refs: Vec<TraitRef>) -> Vec<TraitRef> {
        let mut all = Vec::new();
        let mut stack = trait_refs;
        while let Some(trait_ref) = stack.pop() {
            if all.contains(&trait_ref) {
                continue;
            }
            all.push(trait_ref);
            for super_ref in self.super_traits(trait_ref.trait_id) {
                let substs = crate::fold::subst_substs(
                    &mut self.interner,
                    super_ref.substs,
                    trait_ref.substs,
                );
                stack.push(TraitRef {
                    trait_id: super_ref.trait_id,
                    substs,
                });
            }
        }
        all
    }

    pub fn trait_self_ty(&mut self, trait_ref: TraitRef) -> Ty {
        match self.interner.args(trait_ref.substs).first() {
            Some(GenericArg::Ty(ty)) => *ty,
            _ => self.interner.error(),
        }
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

    /// Lowers one bound on `self_ty`. `relaxed` is where a `?Sized` bound
    /// is recorded, when one is allowed here.
    fn lower_bound(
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
        if let Some(trait_ref) = self.lower_trait_bound(cx, self_ty, path) {
            clauses.push(Clause {
                predicate: Predicate::Trait(trait_ref),
                range: path.range,
            });
        }
    }

    /// The trait reference a bound or impl header writes, with `self_ty` as
    /// its `Self`. `None` if the path does not name a trait (an error was
    /// reported) or uses what is not supported yet.
    pub fn lower_trait_bound(
        &mut self,
        cx: &mut LowerCtx<'_>,
        self_ty: Ty,
        path: &Path,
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
        let args = match &last.args {
            Some(args) if !args.bindings.is_empty() => {
                let message = "associated type bounds (`Trait<Item = T>`) are not supported yet";
                self.error(cx.file, last.range, Code::NotYetSupported, message);
                return None;
            }
            Some(GenericArgs {
                parenthesized: true,
                ..
            }) => {
                let message = "parenthesized `Fn` trait bounds are not supported yet";
                self.error(cx.file, last.range, Code::NotYetSupported, message);
                return None;
            }
            args => args.as_ref(),
        };
        let substs = self.generic_args(
            cx,
            GenericOwner::Trait(trait_id),
            args,
            last.range,
            vec![GenericArg::Ty(self_ty)],
        );
        Some(TraitRef { trait_id, substs })
    }
}
