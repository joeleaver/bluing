//! Type-relative paths: `Type::item`, `Self::Variant`, `Alias::CONST`.

use bluing_base::{Code, TextRange};
use bluing_hir::body::ExprId;
use bluing_hir::hir::{AssocItem, Path};
use bluing_hir::resolve::{PathRes, Res, SelfTyOf};
use bluing_hir::{DefId, GenericOwner, Name, VariantId};
use bluing_ty::ty::{AdtId, CallableId, Substs, Ty, TyKind};

use crate::fn_ctxt::FnCtxt;
use crate::results::AssocValue;

/// What a type-relative path names.
pub enum TypeRelative {
    /// A variant of the enum the type is, with the enum's arguments.
    Variant(VariantId, Substs),
    Item(AssocItem),
}

impl FnCtxt<'_, '_> {
    /// `Type::item`: a variant, or an associated function or constant of
    /// an inherent impl.
    pub fn check_assoc_path(&mut self, expr: ExprId, path: &Path, res: PathRes) -> Ty {
        let range = self.expr_range(expr);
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
            Some(TypeRelative::Item(AssocItem::Fn(id))) => {
                self.results.assoc_values.insert(expr, AssocValue::Fn(id));
                self.fn_item(expr, id)
            }
            Some(TypeRelative::Item(AssocItem::Const(id))) => {
                self.results
                    .assoc_values
                    .insert(expr, AssocValue::Const(id));
                let ty = self.cx.items.const_tys[id];
                self.erase_regions(ty)
            }
            Some(TypeRelative::Item(AssocItem::TypeAlias(_))) | None => self.cx.interner.error(),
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
        let name = path
            .segments
            .last()
            .expect("a partial path has segments")
            .name
            .clone();
        let generic = "associated items of generic types are not supported yet";
        let self_ty = match res.base {
            Res::Def(DefId::Struct(id)) => {
                match self.lifetime_only_substs(GenericOwner::Struct(id)) {
                    Some(substs) => self.intern(TyKind::Adt(AdtId::Struct(id), substs)),
                    None => return not_yet(self, generic),
                }
            }
            Res::Def(DefId::Enum(id)) => match self.lifetime_only_substs(GenericOwner::Enum(id)) {
                Some(substs) => self.intern(TyKind::Adt(AdtId::Enum(id), substs)),
                None => return not_yet(self, generic),
            },
            Res::Def(DefId::TypeAlias(id)) => {
                match self.lifetime_only_substs(GenericOwner::TypeAlias(id)) {
                    Some(_) => {
                        let ty = self.cx.alias_ty(id);
                        self.erase_regions(ty)
                    }
                    None => return not_yet(self, generic),
                }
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
        if let TyKind::Adt(AdtId::Enum(id), substs) = self.kind(self_ty)
            && let Some(&variant) = self.cx.hir.enums[id]
                .variants
                .iter()
                .find(|&&v| self.cx.hir.variants[v].name == name)
        {
            return Some(TypeRelative::Variant(variant, substs));
        }
        self.inherent_item(range, self_ty, &name, false)
            .map(TypeRelative::Item)
    }

    /// Finds the associated function or constant `name` in the inherent impls
    /// of `self_ty`, reporting errors. With `methods_only`, only functions
    /// with a `self` parameter count.
    pub fn inherent_item(
        &mut self,
        range: TextRange,
        self_ty: Ty,
        name: &Name,
        methods_only: bool,
    ) -> Option<AssocItem> {
        let hir = self.cx.hir;
        let simplified = self.cx.simplify(self_ty)?;
        let impls = self
            .cx
            .inherent_impls
            .get(&simplified)
            .cloned()
            .unwrap_or_default();
        for impl_id in impls {
            let impl_self = self.cx.impl_self_ty(impl_id);
            let impl_self = self.erase_regions(impl_self);
            if impl_self != self_ty {
                if self
                    .lifetime_only_substs(GenericOwner::Impl(impl_id))
                    .is_none()
                    && impl_has_item(hir, impl_id, name)
                {
                    let message = "items of generic impls are not supported yet";
                    self.error(range, Code::NotYetSupported, message);
                    return None;
                }
                continue;
            }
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
                    self.check_item_visible(range, item, name);
                    return Some(item);
                }
            }
        }
        if !methods_only {
            self.missing_assoc(range, self_ty, name);
        }
        None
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

fn impl_has_item(hir: &bluing_hir::Hir, impl_id: bluing_hir::ImplId, name: &Name) -> bool {
    hir.impls[impl_id]
        .items
        .iter()
        .any(|&item| assoc_name(hir, item) == Some(name))
}

fn assoc_name(hir: &bluing_hir::Hir, item: AssocItem) -> Option<&Name> {
    match item {
        AssocItem::Fn(id) => Some(&hir.functions[id].name),
        AssocItem::Const(id) => hir.consts[id].name.as_ref(),
        AssocItem::TypeAlias(id) => Some(&hir.type_aliases[id].name),
    }
}
