//! Building THIR from a type-checked body, as rustc's `rustc_mir_build::thir::cx`
//! "mirrors" HIR: each expression with its adjustments applied, wrapped in
//! its scopes.

mod adjust;
mod block;
mod expr;
mod pat;
mod range;

use std::collections::{BTreeMap, HashSet};

use bluing_base::{Diagnostic, TextRange};
use bluing_hir::body::{Body, BodyOwner, ExprId as HirExprId};
use bluing_hir::hir::{AssocItem, Fields};
use bluing_hir::lint::{LintScopeId, LintScopes};
use bluing_hir::resolve::FieldOwner;
use bluing_hir::{FnId, Name};
use bluing_ty::TyCx;
use bluing_ty::generics::Generics;
use bluing_ty::ty::{CallableId, Substs, Ty, TyKind};
use bluing_typeck::TypeckResults;

use super::{Expr, ExprId, ExprKind, LintLevel, Param, Thir};
use crate::scope::{Scope, ScopeNode, ScopeTree};

/// Builds the THIR of `body`, which type checked without errors, and
/// returns it with its root expression and the errors found in its
/// patterns (whose patterns are then [`PatKind::Error`]). `bodies` are
/// every body, for the values of constants in patterns; `generics` the
/// body's, for printing types.
///
/// [`PatKind::Error`]: super::PatKind::Error
pub fn build_thir(
    cx: &mut TyCx<'_>,
    bodies: &BTreeMap<BodyOwner, Body>,
    body: &Body,
    results: &TypeckResults,
    scopes: &ScopeTree,
    lints: &LintScopes,
    generics: &Generics,
) -> (Thir, ExprId, Vec<Diagnostic>) {
    let cast_operands = body
        .exprs
        .iter()
        .filter_map(|(_, expr)| match expr {
            bluing_hir::body::Expr::Cast { expr, .. } => Some(*expr),
            _ => None,
        })
        .collect();
    let mut builder = Builder {
        cx,
        bodies,
        body,
        results,
        scopes,
        lints,
        generics,
        cast_operands,
        thir: Thir::default(),
        diagnostics: Vec::new(),
    };
    builder.thir.lint_root = builder.lint_root(body.expr_ranges[body.root]);
    builder.params();
    let root = builder.mirror_expr(body.root);
    (builder.thir, root, builder.diagnostics)
}

struct Builder<'a, 'cx> {
    cx: &'a mut TyCx<'cx>,
    bodies: &'a BTreeMap<BodyOwner, Body>,
    body: &'a Body,
    results: &'a TypeckResults,
    scopes: &'a ScopeTree,
    lints: &'a LintScopes,
    generics: &'a Generics,
    /// The operands of `as` casts, whose pointer coercions the code wrote.
    cast_operands: HashSet<HirExprId>,
    thir: Thir,
    /// The errors found in patterns.
    diagnostics: Vec<Diagnostic>,
}

impl Builder<'_, '_> {
    fn params(&mut self) {
        if let Some(local) = self.body.self_local {
            let range = self.body.locals[local].range;
            self.thir.params.push(Param {
                ty: self.results.local_tys[local],
                pat: None,
                self_local: Some(local),
                lint_level: LintLevel::Explicit(self.lint_root(range)),
            });
        }
        for &pat in &self.body.params {
            let lowered = self.pat_top(pat);
            let range = self.body.pat_ranges.get(pat).copied().unwrap_or_default();
            self.thir.params.push(Param {
                ty: self.results.pat_tys[pat],
                pat: Some(Box::new(lowered)),
                self_local: None,
                lint_level: LintLevel::Explicit(self.lint_root(range)),
            });
        }
    }

    /// The innermost node with lint level attributes around `range`.
    pub(super) fn lint_root(&self, range: TextRange) -> Option<LintScopeId> {
        self.lints.scope_at(self.body.file, range)
    }

    fn push(&mut self, expr: Expr) -> ExprId {
        self.thir.exprs.alloc(expr)
    }

    /// An expression made for `hir` (an adjustment or a desugaring), with
    /// its temporary scope.
    fn expr_for(&self, hir: HirExprId, kind: ExprKind, ty: Ty) -> Expr {
        Expr {
            kind,
            ty,
            range: self.body.expr_ranges[hir],
            temp_lifetime: self.scopes.temporary_scope(hir),
        }
    }

    /// Wraps `expr` in `node`'s scope, with the lint levels where it is,
    /// and in its destruction scope.
    fn wrap_in_scopes(&mut self, node: ScopeNode, expr: Expr) -> ExprId {
        let (ty, range, temp_lifetime) = (expr.ty, expr.range, expr.temp_lifetime);
        let wrap = |builder: &mut Self, scope: Scope, lint_level: LintLevel, value: Expr| {
            let value = builder.push(value);
            Expr {
                kind: ExprKind::Scope {
                    scope,
                    value,
                    lint_level,
                },
                ty,
                range,
                temp_lifetime,
            }
        };
        let lint_level = LintLevel::Explicit(self.lint_root(range));
        let mut expr = wrap(self, Scope::node(node), lint_level, expr);
        if let Some(destruction) = self.scopes.destruction_scope(node) {
            expr = wrap(self, destruction, LintLevel::Inherited, expr);
        }
        self.push(expr)
    }

    /// A function item value: `fun` of a call.
    fn fn_item(&mut self, hir: HirExprId, method: FnId, substs: Substs) -> ExprId {
        let ty = self
            .cx
            .interner
            .intern(TyKind::FnDef(CallableId::Fn(method), substs));
        let expr = self.expr_for(hir, ExprKind::ZstLiteral, ty);
        self.push(expr)
    }

    /// The method `name` of the lang item trait `lang`.
    fn lang_method(&self, lang: &str, name: &str) -> FnId {
        let trait_id = self
            .cx
            .lang_trait(lang)
            .unwrap_or_else(|| panic!("the standard library defines `{lang}`"));
        let name = Name::new(name);
        self.cx.hir.traits[trait_id]
            .items
            .iter()
            .find_map(|&item| match item {
                AssocItem::Fn(id) if self.cx.hir.functions[id].name == name => Some(id),
                _ => None,
            })
            .unwrap_or_else(|| panic!("`{lang}` has a method `{name}`"))
    }

    fn fields(&self, owner: FieldOwner) -> &Fields {
        match owner {
            FieldOwner::Struct(id) => &self.cx.hir.structs[id].fields,
            FieldOwner::Variant(id) => &self.cx.hir.variants[id].fields,
        }
    }

    fn field_index(&self, owner: FieldOwner, name: &Name) -> usize {
        match self.fields(owner) {
            Fields::Record(fields) | Fields::Tuple(fields) => fields
                .iter()
                .position(|field| field.name == *name)
                .expect("type checking found the field"),
            Fields::Unit => unreachable!("a unit struct has no fields to name"),
        }
    }

    fn field_count(&self, owner: FieldOwner) -> usize {
        match self.fields(owner) {
            Fields::Record(fields) | Fields::Tuple(fields) => fields.len(),
            Fields::Unit => 0,
        }
    }
}
