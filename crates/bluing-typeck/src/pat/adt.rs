//! Patterns that name a struct, variant or constant: struct, tuple struct
//! and path patterns.

use bluing_base::Code;
use bluing_hir::DefId;
use bluing_hir::body::{Expr, ExprId, FieldPat, PatId, PathExpr};
use bluing_hir::hir::{Fields, Path};
use bluing_hir::resolve::{FieldOwner, Res, SelfTyOf};
use bluing_ty::ty::Ty;

use super::spread;
use crate::adt::Named;
use crate::assoc::TypeRelative;
use crate::fn_ctxt::FnCtxt;
use crate::results::{AssocValue, BindingMode};

impl FnCtxt<'_, '_> {
    pub(super) fn check_struct_pat(
        &mut self,
        pat: PatId,
        path: &Path,
        fields: &[FieldPat],
        has_rest: bool,
        expected: Ty,
        mode: BindingMode,
    ) {
        let range = self.pat_range(pat);
        let error = self.cx.interner.error();
        let Some(named) = self.named_struct(path.range, path) else {
            for field in fields {
                self.check_pat(field.pat, error, mode);
            }
            return;
        };
        self.results.pat_owners.insert(pat, named.owner);
        self.demand_eq(range, expected, named.ty);
        let field_count = match self.fields_of(named.owner) {
            Fields::Record(fields) | Fields::Tuple(fields) => fields.len(),
            Fields::Unit => 0,
        };
        let mut seen = vec![false; field_count];
        for field in fields {
            match self.field_index(named.owner, &field.name) {
                Some(index) => {
                    if seen[index] {
                        let message = format!(
                            "field `{}` is bound more than once in the pattern",
                            field.name
                        );
                        self.error(field.range, Code::Duplicate, message);
                    }
                    seen[index] = true;
                    self.check_field_visible(field.range, named.owner, index, &field.name);
                    let ty = self.field_ty(named.owner, index, named.substs, field.range);
                    self.check_pat(field.pat, ty, mode);
                }
                None => {
                    let message = format!(
                        "`{}` does not have a field named `{}`",
                        named.name, field.name
                    );
                    self.error(field.range, Code::Unresolved, message);
                    self.check_pat(field.pat, error, mode);
                }
            }
        }
        if !has_rest {
            let missing: Vec<String> = (0..field_count)
                .filter(|&i| !seen[i])
                .map(|i| format!("`{}`", self.field_name(named.owner, i)))
                .collect();
            if !missing.is_empty() {
                let message = format!(
                    "pattern does not mention fields {}; add them or `..`",
                    missing.join(", ")
                );
                self.error(range, Code::MissingFields, message);
            }
        }
    }

    pub(super) fn check_tuple_struct_pat(
        &mut self,
        pat: PatId,
        path: &Path,
        elements: &[PatId],
        rest: Option<usize>,
        expected: Ty,
        mode: BindingMode,
    ) {
        let range = self.pat_range(pat);
        let error = self.cx.interner.error();
        let named = self.named_struct(path.range, path);
        let field_count = match &named {
            Some(named) => match self.fields_of(named.owner) {
                Fields::Tuple(fields) => Some(fields.len()),
                _ => {
                    let message = format!(
                        "expected tuple struct or tuple variant, found {} `{}`",
                        self.owner_kind(named),
                        named.name
                    );
                    self.error(path.range, Code::WrongKind, message);
                    None
                }
            },
            None => None,
        };
        let (Some(named), Some(field_count)) = (named, field_count) else {
            for &element in elements {
                self.check_pat(element, error, mode);
            }
            return;
        };
        self.results.pat_owners.insert(pat, named.owner);
        self.demand_eq(range, expected, named.ty);
        let fits = match rest {
            None => elements.len() == field_count,
            Some(_) => elements.len() <= field_count,
        };
        if !fits {
            let message = format!(
                "this pattern has {} field{}, but the corresponding {} has {field_count} field{}",
                elements.len(),
                if elements.len() == 1 { "" } else { "s" },
                self.owner_kind(&named),
                if field_count == 1 { "" } else { "s" },
            );
            self.error(range, Code::Pattern, message);
        }
        if let (Some(Res::SelfTy(_)), FieldOwner::Struct(id)) =
            (self.body.path_res(path).map(|res| res.base), named.owner)
        {
            self.check_self_ctor_visible(path.range, id);
        }
        for (position, index) in spread(elements.len(), rest, field_count).enumerate() {
            let ty = if fits {
                self.field_ty(named.owner, index, named.substs, range)
            } else {
                error
            };
            self.check_pat(elements[position], ty, mode);
        }
    }

    /// `tuple struct`, `unit variant`, ... for messages.
    fn owner_kind(&self, named: &Named) -> &'static str {
        match (self.fields_of(named.owner), named.is_variant) {
            (Fields::Unit, false) => "unit struct",
            (Fields::Unit, true) => "unit variant",
            (Fields::Tuple(_), false) => "tuple struct",
            (Fields::Tuple(_), true) => "tuple variant",
            (Fields::Record(_), false) => "struct",
            (Fields::Record(_), true) => "struct variant",
        }
    }

    /// The type of a path in a pattern, which must name a unit struct, a
    /// unit variant or a constant. `pat` is the path pattern, to record what
    /// it matches; `None` for a bound of a range pattern.
    pub(super) fn check_path_pat_expr(&mut self, pat: Option<PatId>, expr: ExprId) -> Ty {
        let ty = self.path_pat_ty(pat, expr);
        self.results.expr_tys.insert(expr, ty);
        ty
    }

    fn path_pat_ty(&mut self, pat: Option<PatId>, expr: ExprId) -> Ty {
        let error = self.cx.interner.error();
        let body = self.body;
        let Expr::Path(PathExpr::Item(path)) = &body.exprs[expr] else {
            return self.check_expr(expr);
        };
        let range = self.expr_range(expr);
        let Some(res) = body.path_res(path) else {
            return error;
        };
        if res.unresolved_segments > 0 {
            return match self.type_relative(range, path, res) {
                Some(TypeRelative::Variant(id, substs)) => {
                    self.results
                        .assoc_values
                        .insert(expr, AssocValue::Variant(id));
                    let named = self.variant_named(id, substs);
                    self.unit_pat(pat, path, Some(named))
                }
                Some(
                    TypeRelative::Item(bluing_hir::hir::AssocItem::Const(id), impl_substs)
                    | TypeRelative::TraitItem(bluing_hir::hir::AssocItem::Const(id), impl_substs),
                ) => {
                    self.results
                        .assoc_values
                        .insert(expr, AssocValue::Const(id));
                    self.results.call_substs.insert(expr, impl_substs);
                    let ty = self.cx.items.const_tys[id];
                    let ty = bluing_ty::fold::subst(&mut self.cx.interner, ty, impl_substs);
                    self.normalize(ty, range)
                }
                Some(TypeRelative::Item(..) | TypeRelative::TraitItem(..)) => {
                    let message =
                        "expected unit struct, unit variant or constant, found associated function";
                    self.error(range, Code::WrongKind, message);
                    error
                }
                None => error,
            };
        }
        match res.base {
            Res::Def(DefId::Struct(_) | DefId::Variant(_)) | Res::SelfTy(SelfTyOf::Impl(_)) => {
                self.unit_pat(pat, path, None)
            }
            _ if !self.check_segment_args(path, &[]) => error,
            Res::Def(DefId::Const(id)) => {
                let ty = self.cx.items.const_tys[id];
                self.normalize(ty, range)
            }
            Res::Def(DefId::Static(_)) => {
                self.error(
                    range,
                    Code::WrongKind,
                    "statics cannot be referenced in patterns",
                );
                error
            }
            // In a struct's or enum's definition, `Self` is only a type.
            Res::SelfTy(SelfTyOf::Struct(_) | SelfTyOf::Enum(_)) => {
                let message =
                    "expected unit struct, unit variant or constant, found self type `Self`";
                self.error(range, Code::WrongKind, message);
                error
            }
            Res::GenericParam(_) => {
                let message = "constant parameters cannot be referenced in patterns";
                self.error(range, Code::WrongKind, message);
                error
            }
            Res::Def(DefId::Fn(_)) => {
                let message = "expected unit struct, unit variant or constant, found function";
                self.error(range, Code::WrongKind, message);
                error
            }
            // Anything else was reported during name resolution.
            _ => error,
        }
    }

    /// The type of a path pattern naming a struct or variant (`named`, if
    /// already known), which must be a unit one.
    fn unit_pat(&mut self, pat: Option<PatId>, path: &Path, named: Option<Named>) -> Ty {
        let error = self.cx.interner.error();
        let Some(named) = named.or_else(|| self.named_struct(path.range, path)) else {
            return error;
        };
        if !matches!(self.fields_of(named.owner), Fields::Unit) {
            let message = format!(
                "expected unit struct, unit variant or constant, found {} `{}`",
                self.owner_kind(&named),
                named.name
            );
            self.error(path.range, Code::WrongKind, message);
            return error;
        }
        if let Some(pat) = pat {
            self.results.pat_owners.insert(pat, named.owner);
        }
        named.ty
    }
}
