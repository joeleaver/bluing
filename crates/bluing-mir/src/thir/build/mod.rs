//! Building THIR from a type-checked body, as rustc's `rustc_mir_build::thir::cx`
//! "mirrors" HIR: each expression with its adjustments applied, wrapped in
//! its scopes.

mod adjust;
mod block;
mod expr;
mod pat;

use std::collections::{BTreeMap, HashSet};

use bluing_hir::body::{Body, BodyOwner, ExprId as HirExprId};
use bluing_hir::hir::{AssocItem, Fields};
use bluing_hir::resolve::FieldOwner;
use bluing_hir::{FnId, Name};
use bluing_ty::TyCx;
use bluing_ty::ty::{CallableId, Substs, Ty, TyKind};
use bluing_typeck::TypeckResults;

use super::{Expr, ExprId, ExprKind, Param, Thir};
use crate::scope::{Scope, ScopeNode, ScopeTree};

/// Builds the THIR of `body`, which type checked without errors, and
/// returns it with its root expression. `bodies` are every body, for the
/// values of constants in patterns.
pub fn build_thir(
    cx: &mut TyCx<'_>,
    bodies: &BTreeMap<BodyOwner, Body>,
    body: &Body,
    results: &TypeckResults,
    scopes: &ScopeTree,
) -> (Thir, ExprId) {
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
        cast_operands,
        thir: Thir::default(),
    };
    builder.params();
    let root = builder.mirror_expr(body.root);
    (builder.thir, root)
}

struct Builder<'a, 'cx> {
    cx: &'a mut TyCx<'cx>,
    bodies: &'a BTreeMap<BodyOwner, Body>,
    body: &'a Body,
    results: &'a TypeckResults,
    scopes: &'a ScopeTree,
    /// The operands of `as` casts, whose pointer coercions the code wrote.
    cast_operands: HashSet<HirExprId>,
    thir: Thir,
}

impl Builder<'_, '_> {
    fn params(&mut self) {
        if let Some(local) = self.body.self_local {
            self.thir.params.push(Param {
                ty: self.results.local_tys[local],
                pat: None,
                self_local: Some(local),
            });
        }
        for &pat in &self.body.params {
            let lowered = self.pat_top(pat);
            self.thir.params.push(Param {
                ty: self.results.pat_tys[pat],
                pat: Some(Box::new(lowered)),
                self_local: None,
            });
        }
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

    /// Wraps `expr` in `node`'s scope and destruction scope.
    fn wrap_in_scopes(&mut self, node: ScopeNode, expr: Expr) -> ExprId {
        let (ty, range, temp_lifetime) = (expr.ty, expr.range, expr.temp_lifetime);
        let wrap = |builder: &mut Self, scope: Scope, value: Expr| {
            let value = builder.push(value);
            Expr {
                kind: ExprKind::Scope { scope, value },
                ty,
                range,
                temp_lifetime,
            }
        };
        let mut expr = wrap(self, Scope::node(node), expr);
        if let Some(destruction) = self.scopes.destruction_scope(node) {
            expr = wrap(self, destruction, expr);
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
