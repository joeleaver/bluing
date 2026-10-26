//! Type-relative paths: `Type::item`, `Self::Variant`, `Alias::CONST`.

use bluing_base::{Code, TextRange};
use bluing_hir::body::ExprId;
use bluing_hir::hir::{AssocItem, Path};
use bluing_hir::resolve::{PathRes, Res, SelfTyOf};
use bluing_hir::{DefId, GenericOwner, ImplId, Name, VariantId};
use bluing_ty::ty::{AdtId, CallableId, Substs, Ty, TyKind};

use crate::fn_ctxt::FnCtxt;
use crate::results::AssocValue;

/// What a type-relative path names.
pub enum TypeRelative {
    /// A variant of the enum the type is, with the enum's arguments.
    Variant(VariantId, Substs),
    /// An item of an inherent impl, with the impl's arguments.
    Item(AssocItem, Substs),
}

impl FnCtxt<'_, '_> {
    /// `Type::item`: a variant, or an associated function or constant of
    /// an inherent impl.
    pub fn check_assoc_path(&mut self, expr: ExprId, path: &Path, res: PathRes) -> Ty {
        let range = self.expr_range(expr);
        let last_args = path
            .segments
            .last()
            .and_then(|segment| segment.args.as_ref());
        match self.type_relative(range, path, res) {
            Some(TypeRelative::Variant(id, substs)) => {
                self.results
                    .assoc_values
                    .insert(expr, AssocValue::Variant(id));
                let parent = self.cx.hir.variants[id].parent;
                let adt = self.intern(TyKind::Adt(AdtId::Enum(parent), substs));
                let fields = self.cx.hir.variants[id].fields.clone();
                self.ctor_ty(CallableId::VariantCtor(id), &fields, adt, substs)
            }
            Some(TypeRelative::Item(AssocItem::Fn(id), impl_substs)) => {
                self.results.assoc_values.insert(expr, AssocValue::Fn(id));
                self.fn_item(range, id, last_args, Some(impl_substs))
            }
            Some(TypeRelative::Item(AssocItem::Const(id), impl_substs)) => {
                self.results
                    .assoc_values
                    .insert(expr, AssocValue::Const(id));
                self.results.call_substs.insert(expr, impl_substs);
                let ty = self.cx.items.const_tys[id];
                let ty = bluing_ty::fold::subst(&mut self.cx.interner, ty, impl_substs);
                self.erase_regions(ty)
            }
            Some(TypeRelative::Item(AssocItem::TypeAlias(_), _)) | None => self.cx.interner.error(),
        }
    }

    /// What the last segment of `path` names in the type its other segments
    /// name: a variant of an enum (which comes first, as in rustc), or an
    /// item of an inherent impl. Returns `None` after reporting an error.
    pub fn type_relative(
        &mut self,
        range: TextRange,
        path: &Path,
        res: PathRes,
    ) -> Option<TypeRelative> {
        let not_yet = |fcx: &mut Self, message: &str| {
            fcx.error(range, Code::NotYetSupported, message);
            None
        };
        if res.unresolved_segments > 1 {
            return not_yet(
                self,
                "paths through several associated items are not supported yet",
            );
        }
        let count = path.segments.len();
        let name = path.segments[count - 1].name.clone();
        let type_args = (count >= 2)
            .then(|| path.segments[count - 2].args.as_ref())
            .flatten();
        let allowed: Vec<usize> = (count.saturating_sub(2)..count).collect();
        self.check_segment_args(path, &allowed);
        let self_ty = match res.base {
            Res::Def(DefId::Struct(id)) => {
                let substs = self.path_substs(GenericOwner::Struct(id), type_args, range, None);
                self.intern(TyKind::Adt(AdtId::Struct(id), substs))
            }
            Res::Def(DefId::Enum(id)) => {
                let substs = self.path_substs(GenericOwner::Enum(id), type_args, range, None);
                self.intern(TyKind::Adt(AdtId::Enum(id), substs))
            }
            Res::Def(DefId::TypeAlias(id)) => {
                let substs = self.path_substs(GenericOwner::TypeAlias(id), type_args, range, None);
                let ty = self.cx.alias_ty(id);
                let ty = bluing_ty::fold::subst(&mut self.cx.interner, ty, substs);
                self.erase_regions(ty)
            }
            Res::SelfTy(SelfTyOf::Impl(id)) => {
                let ty = self.cx.impl_self_ty(id);
                self.erase_regions(ty)
            }
            Res::PrimTy(_) => {
                return not_yet(
                    self,
                    "associated items of primitive types come with the standard library and are not supported yet",
                );
            }
            Res::GenericParam(_)
            | Res::Def(DefId::Trait(_))
            | Res::QualifiedSelf
            | Res::SelfTy(_) => {
                return not_yet(self, "associated items of traits are not supported yet");
            }
            _ => return None,
        };
        self.register_wf(self_ty, range);
        if let TyKind::Adt(AdtId::Enum(id), substs) = self.kind(self_ty)
            && let Some(&variant) = self.cx.hir.enums[id]
                .variants
                .iter()
                .find(|&&v| self.cx.hir.variants[v].name == name)
        {
            if path.segments[count - 1].args.is_some() {
                let message =
                    format!("generic arguments are not allowed on the variant `{name}` here");
                self.error(path.segments[count - 1].range, Code::GenericArgs, message);
            }
            return Some(TypeRelative::Variant(variant, substs));
        }
        self.inherent_item(range, self_ty, &name, false)
            .map(|(item, substs)| TypeRelative::Item(item, substs))
    }

    /// Finds the associated function or constant `name` in the inherent impls
    /// that apply to `self_ty`, reporting errors. With `methods_only`, only
    /// functions with a `self` parameter count. Returns the item and the
    /// impl's arguments, whose bounds the code at `range` must satisfy.
    pub fn inherent_item(
        &mut self,
        range: TextRange,
        self_ty: Ty,
        name: &Name,
        methods_only: bool,
    ) -> Option<(AssocItem, Substs)> {
        let mut found = Vec::new();
        for (impl_id, item) in self.inherent_items_named(self_ty, name, methods_only) {
            if self.impl_applies(impl_id, self_ty) {
                found.push((impl_id, item));
            }
        }
        let (impl_id, item) = match found.as_slice() {
            [] => {
                if !methods_only {
                    self.missing_assoc(range, self_ty, name);
                }
                return None;
            }
            [one] => *one,
            _ => {
                let message = format!("multiple applicable items named `{name}` in scope");
                self.error(range, Code::Ambiguous, message);
                return None;
            }
        };
        let substs = self.instantiate(GenericOwner::Impl(impl_id), range);
        let impl_self = self.impl_self_ty_with(impl_id, substs);
        self.unify(impl_self, self_ty);
        self.check_item_visible(range, item, name);
        Some((item, substs))
    }

    /// The items named `name` in the inherent impls of types like `self_ty`
    /// (whether or not the impls apply to it), with their impls.
    pub fn inherent_items_named(
        &mut self,
        self_ty: Ty,
        name: &Name,
        methods_only: bool,
    ) -> Vec<(ImplId, AssocItem)> {
        let hir = self.cx.hir;
        let self_ty = self.shallow(self_ty);
        let Some(simplified) = self.cx.simplify(self_ty) else {
            return Vec::new();
        };
        let impls = self
            .cx
            .inherent_impls
            .get(&simplified)
            .cloned()
            .unwrap_or_default();
        let mut items = Vec::new();
        for impl_id in impls {
            for &item in &hir.impls[impl_id].items {
                let found = match item {
                    AssocItem::Fn(id) => {
                        hir.functions[id].name == *name
                            && (!methods_only || hir.functions[id].self_param.is_some())
                    }
                    AssocItem::Const(id) => {
                        !methods_only && hir.consts[id].name.as_ref() == Some(name)
                    }
                    AssocItem::TypeAlias(_) => false,
                };
                if found {
                    items.push((impl_id, item));
                }
            }
        }
        items
    }

    /// Whether the self type of an impl can be `self_ty`, changing nothing.
    pub fn impl_applies(&mut self, impl_id: ImplId, self_ty: Ty) -> bool {
        let snapshot = self.infer.snapshot();
        let substs =
            crate::traits::fresh_substs(self.cx, &mut self.infer, GenericOwner::Impl(impl_id));
        let impl_self = self.impl_self_ty_with(impl_id, substs);
        let applies = self.unify(impl_self, self_ty);
        self.infer.rollback_to(snapshot);
        applies
    }

    /// The self type of an impl for the given arguments, as seen in bodies.
    pub fn impl_self_ty_with(&mut self, impl_id: ImplId, substs: Substs) -> Ty {
        let ty = self.cx.impl_self_ty(impl_id);
        let ty = bluing_ty::fold::subst(&mut self.cx.interner, ty, substs);
        self.erase_regions(ty)
    }

    fn check_item_visible(&mut self, range: TextRange, item: AssocItem, name: &Name) {
        let def = match item {
            AssocItem::Fn(id) => DefId::Fn(id),
            AssocItem::Const(id) => DefId::Const(id),
            AssocItem::TypeAlias(id) => DefId::TypeAlias(id),
        };
        let visible =
            self.cx.resolutions.def_visibilities[&def].is_accessible_from(self.cx.hir, self.module);
        if !visible {
            self.error(
                range,
                Code::Private,
                format!("associated item `{name}` is private"),
            );
        }
    }

    fn missing_assoc(&mut self, range: TextRange, self_ty: Ty, name: &Name) {
        if self.some_trait_has_item(name) {
            let message = "associated items of traits are not supported yet";
            self.error(range, Code::NotYetSupported, message);
            return;
        }
        let message = format!(
            "no function or associated item named `{name}` found for `{}`",
            self.display(self_ty)
        );
        self.error(range, Code::Unresolved, message);
    }

    /// Whether any trait declares an item called `name`: a missing inherent
    /// item may then be a trait item, which milestone 3c handles.
    pub fn some_trait_has_item(&self, name: &Name) -> bool {
        let hir = self.cx.hir;
        hir.traits.iter().any(|(_, t)| {
            t.items
                .iter()
                .any(|&item| assoc_name(hir, item) == Some(name))
        })
    }
}

fn assoc_name(hir: &bluing_hir::Hir, item: AssocItem) -> Option<&Name> {
    match item {
        AssocItem::Fn(id) => Some(&hir.functions[id].name),
        AssocItem::Const(id) => hir.consts[id].name.as_ref(),
        AssocItem::TypeAlias(id) => Some(&hir.type_aliases[id].name),
    }
}
