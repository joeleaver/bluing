//! Paths to associated types: `T::Item` (through the bounds of `T`),
//! `Self::Item` (in a trait or a trait impl) and `<T as Trait>::Item`.

use bluing_base::lint::Lint;
use bluing_base::{Code, Diagnostic, TextRange};
use bluing_hir::hir::{GenericParamKind, Path, TypeRefKind, WherePredicate};
use bluing_hir::resolve::{PathRes, Res, SelfTyOf};
use bluing_hir::{GenericOwner, GenericParamId, Name};

use crate::TyCx;
use crate::coherence::TraitRef;
use crate::generics::{generics_of, hir_params, param_index};
use crate::lower::{LowerCtx, RegionMode};
use crate::predicates::{Clause, Predicate};
use crate::ty::{AdtId, AliasTy, Ty, TyKind};

impl TyCx<'_> {
    /// Lowers a path whose last segment names an associated type.
    pub(crate) fn lower_assoc_path(
        &mut self,
        cx: &mut LowerCtx<'_>,
        path: &Path,
        res: PathRes,
    ) -> Ty {
        let error = self.interner.error();
        let range = path.range;
        if res.unresolved_segments > 1 {
            let message = "paths through several associated types are not supported yet";
            self.error(cx.file, range, Code::NotYetSupported, message);
            return error;
        }
        let last = path.segments.last().expect("a partial path has segments");
        if last.args.is_some() {
            let message = "generic associated types are not supported yet";
            self.error(cx.file, last.range, Code::NotYetSupported, message);
            return error;
        }
        let name = last.name.clone();
        let count = path.segments.len();
        if count >= 2 && path.segments[count - 2].args.is_some() && res.base != Res::QualifiedSelf {
            let message = format!(
                "generic arguments are not allowed on `{}` here",
                path.segments[count - 2].name
            );
            self.error(
                cx.file,
                path.segments[count - 2].range,
                Code::GenericArgs,
                message,
            );
        }
        let alias = match res.base {
            Res::QualifiedSelf => {
                let Some(qself) = &path.qself else {
                    return error;
                };
                let self_ty = self.lower_ty(cx, &qself.ty);
                match &qself.trait_ref {
                    Some(trait_path) => {
                        let Some(trait_ref) = self.lower_trait_bound(cx, self_ty, trait_path, None)
                        else {
                            return error;
                        };
                        match self.trait_assoc_type(trait_ref.trait_id, &name) {
                            Some(item) => Some(AliasTy {
                                item,
                                substs: trait_ref.substs,
                            }),
                            None => {
                                let message = format!(
                                    "cannot find associated type `{name}` in trait `{}`",
                                    self.hir.traits[trait_ref.trait_id].name
                                );
                                self.error(cx.file, last.range, Code::Unresolved, message);
                                return error;
                            }
                        }
                    }
                    None => {
                        self.ambiguous_assoc(cx.file, range, &name);
                        return error;
                    }
                }
            }
            Res::GenericParam(id) => {
                let bounds = self.param_bounds(id);
                let param = self
                    .interner
                    .intern(TyKind::Param(param_index(self.hir, id)));
                self.alias_from_bounds(cx, last.range, param, bounds, &name)
            }
            Res::SelfTy(SelfTyOf::Trait(id)) => {
                let substs = self.identity_substs(GenericOwner::Trait(id));
                let self_ty = self
                    .interner
                    .intern(TyKind::Param(crate::ty::ParamIndex(0)));
                let bounds = vec![TraitRef {
                    trait_id: id,
                    substs,
                }];
                self.alias_from_bounds(cx, last.range, self_ty, bounds, &name)
            }
            Res::SelfTy(SelfTyOf::Impl(id)) => match self.impl_trait_ref(id) {
                Some(trait_ref) => {
                    let found = self.find_assoc_type(trait_ref, &name);
                    if found.is_some() {
                        self.ambiguous_with_variant(cx.file, range, id, &name);
                    }
                    if found.is_none() {
                        let message = format!(
                            "associated type `{name}` not found for `{}`",
                            self.hir.traits[trait_ref.trait_id].name
                        );
                        self.error(cx.file, last.range, Code::Unresolved, message);
                    }
                    found
                }
                None => {
                    let message = "inherent associated types are not supported in Bluing";
                    self.error(cx.file, last.range, Code::Unsupported, message);
                    None
                }
            },
            Res::Error => None,
            _ => {
                self.ambiguous_assoc(cx.file, range, &name);
                None
            }
        };
        match alias {
            Some(alias) => self.interner.intern(TyKind::Alias(alias)),
            None => error,
        }
    }

    /// `Self::Name` in a type, where `Self` is an enum with a variant
    /// `Name`, names the associated type but looks like the variant
    /// (rustc's `ambiguous_associated_items` lint).
    fn ambiguous_with_variant(
        &mut self,
        file: bluing_base::FileId,
        range: TextRange,
        impl_id: bluing_hir::ImplId,
        name: &Name,
    ) {
        let self_ty = self.impl_self_ty(impl_id);
        let TyKind::Adt(AdtId::Enum(id), _) = *self.interner.kind(self_ty) else {
            return;
        };
        let hir = self.hir;
        if hir.enums[id]
            .variants
            .iter()
            .any(|&variant| hir.variants[variant].name == *name)
        {
            let message = format!(
                "ambiguous associated item: `Self::{name}` names both an associated type and a \
                 variant; write `<Self as Trait>::{name}` for the type"
            );
            self.diagnostics.push(Diagnostic::lint(
                file,
                range,
                Lint::AmbiguousAssociatedItems,
                message,
            ));
        }
    }

    fn ambiguous_assoc(&mut self, file: bluing_base::FileId, range: TextRange, name: &Name) {
        let message = format!(
            "ambiguous associated type: write `<Type as Trait>::{name}` to say which trait's `{name}`"
        );
        self.error(file, range, Code::Ambiguous, message);
    }

    /// The associated type `name` of `self_ty` from the traits it is known
    /// to implement (with what they imply), which must name one.
    fn alias_from_bounds(
        &mut self,
        cx: &LowerCtx<'_>,
        range: TextRange,
        self_ty: Ty,
        bounds: Vec<TraitRef>,
        name: &Name,
    ) -> Option<AliasTy> {
        let mut found: Vec<AliasTy> = Vec::new();
        for trait_ref in self.elaborate_traits(bounds) {
            if self.trait_self_ty(trait_ref) != self_ty {
                continue;
            }
            if let Some(item) = self.trait_assoc_type(trait_ref.trait_id, name) {
                let alias = AliasTy {
                    item,
                    substs: trait_ref.substs,
                };
                if !found.contains(&alias) {
                    found.push(alias);
                }
            }
        }
        match found.as_slice() {
            [alias] => Some(*alias),
            [] => {
                let message = format!(
                    "associated type `{name}` not found for `{}`",
                    self.display(self_ty, cx.generics)
                );
                self.error(cx.file, range, Code::Unresolved, message);
                None
            }
            _ => {
                let message = format!(
                    "ambiguous associated type `{name}`: several bounds of `{}` have one",
                    self.display(self_ty, cx.generics)
                );
                self.error(cx.file, range, Code::Ambiguous, message);
                None
            }
        }
    }

    /// The trait bounds written on a type parameter itself: inline, or in a
    /// where clause on exactly the parameter. Looking only at these (as
    /// rustc does) lets other bounds name the parameter's associated types.
    pub fn param_bounds(&mut self, id: GenericParamId) -> Vec<TraitRef> {
        if let Some(bounds) = self.param_bounds.get(&id) {
            return bounds.clone();
        }
        if !self.param_bounds_in_progress.insert(id) {
            return Vec::new();
        }
        let hir = self.hir;
        let owner = id.owner;
        let generics = generics_of(hir, owner);
        let file = self.owner_file(owner);
        let mut cx = self.signature_ctx(file, &generics, RegionMode::Forbidden, "bounds");
        cx.self_ty = self.owner_self_ty(owner);
        let self_ty = self.interner.intern(TyKind::Param(param_index(hir, id)));
        // The bounds are lowered again, for real, with the item's predicates;
        // their diagnostics are reported then.
        let reported = self.diagnostics.len();
        let mut clauses: Vec<Clause> = Vec::new();
        let params = hir_params(hir, owner);
        if let GenericParamKind::Type { bounds, .. } = &params.params[id.index as usize].kind {
            for bound in bounds {
                self.lower_bound(&mut cx, self_ty, bound, None, &mut clauses);
            }
        }
        for predicate in &params.where_predicates {
            let WherePredicate::Type { ty, bounds } = predicate else {
                continue;
            };
            let is_param = match &ty.kind {
                TypeRefKind::Path(path) => matches!(
                    cx.paths.path(path),
                    Some(res) if res.unresolved_segments == 0 && res.base == Res::GenericParam(id)
                ),
                _ => false,
            };
            if is_param {
                for bound in bounds {
                    self.lower_bound(&mut cx, self_ty, bound, None, &mut clauses);
                }
            }
        }
        self.diagnostics.truncate(reported);
        let bounds: Vec<TraitRef> = clauses
            .into_iter()
            .filter_map(|clause| match clause.predicate {
                Predicate::Trait(trait_ref) => Some(trait_ref),
                Predicate::Projection(_) => None,
            })
            .collect();
        self.param_bounds_in_progress.remove(&id);
        self.param_bounds.insert(id, bounds.clone());
        bounds
    }
}
