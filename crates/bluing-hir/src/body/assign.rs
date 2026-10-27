//! Lowering of assignments, including destructuring ones. As in rustc,
//! `(a, S { x: b, .. }) = rhs` becomes
//! `{ let (lhs, S { x: lhs, .. }) = rhs; a = lhs; b = lhs; }` with a fresh
//! local for each `lhs`. Whether a path or call on the left is a place or a
//! unit or tuple struct pattern depends on what it resolves to.

use bluing_base::{Code, TextRange};
use bluing_syntax::ra_ap_syntax::{
    AstNode,
    ast::{self, HasArgList, RangeItem},
};

use super::lower::Lowerer;
use super::{
    BindingAnnotation, Block, Expr, ExprId, FieldPat, Local, LocalId, Pat, PatId, PathExpr, Stmt,
};
use crate::hir::{Fields, Path};
use crate::resolve::{Res, peek_value_path};
use crate::{DefId, Name};

/// What one part of an assignment's left-hand side is.
enum Assignee {
    /// An expression assigned to.
    Place(ExprId),
    /// A pattern that destructures the value.
    Pat(PatId),
}

/// The shape of struct a path must name to be a pattern on the left of an
/// assignment.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CtorShape {
    Unit,
    Tuple,
}

impl Lowerer<'_, '_> {
    pub(super) fn assign(&mut self, lhs: Option<ast::Expr>, rhs: Option<ast::Expr>) -> Expr {
        let mut places = Vec::new();
        let lhs = self.assignee(lhs, &mut places);
        let rhs = self.expr(rhs);
        let pat = match lhs {
            Assignee::Place(place) => return Expr::Assign { lhs: place, rhs },
            Assignee::Pat(pat) => pat,
        };
        let pat_range = self.pat_ranges.get(pat).copied().unwrap_or_default();
        let rhs_range = self.expr_ranges.get(rhs).copied().unwrap_or_default();
        let mut stmts = vec![Stmt::Let {
            pat,
            ty: None,
            init: Some(rhs),
            else_branch: None,
            from_assignment: true,
            range: pat_range.cover(rhs_range),
        }];
        for (local, place) in places {
            let range = self.expr_ranges.get(place).copied().unwrap_or_default();
            let value = self.alloc(Expr::Path(PathExpr::Local(local)), range);
            let assign = self.alloc(
                Expr::Assign {
                    lhs: place,
                    rhs: value,
                },
                range,
            );
            stmts.push(Stmt::Expr {
                expr: assign,
                has_semi: true,
            });
        }
        Expr::Block(Block {
            stmts,
            tail: None,
            target: None,
            is_unsafe: false,
        })
    }

    /// Lowers part of a left-hand side. The places inside a pattern are
    /// appended to `places`, each with the fresh local that stands for it.
    fn assignee(
        &mut self,
        expr: Option<ast::Expr>,
        places: &mut Vec<(LocalId, ExprId)>,
    ) -> Assignee {
        let Some(expr) = expr else {
            return Assignee::Place(self.expr(None));
        };
        let range = expr.syntax().text_range();
        let pat = match &expr {
            ast::Expr::ParenExpr(e) => return self.assignee(e.expr(), places),
            ast::Expr::UnderscoreExpr(_) => Pat::Wild,
            ast::Expr::TupleExpr(e) => {
                let (elements, rest) = self.assignee_list(e.fields(), "tuple", places);
                Pat::Tuple { elements, rest }
            }
            ast::Expr::ArrayExpr(e) => match e.kind() {
                ast::ArrayExprKind::ElementList(elements) => self.slice_assignee(elements, places),
                ast::ArrayExprKind::Repeat { .. } => {
                    return Assignee::Place(self.expr(Some(expr)));
                }
            },
            ast::Expr::CallExpr(e) => {
                let callee = match e.expr() {
                    Some(ast::Expr::PathExpr(callee)) => callee.path(),
                    _ => None,
                };
                let Some(callee) = callee else {
                    return Assignee::Place(self.expr(Some(expr)));
                };
                let callee_range = callee.syntax().text_range();
                let callee = self.path_expr(&callee);
                let path = match callee {
                    Expr::Path(PathExpr::Item(path))
                        if self.names_ctor(&path, CtorShape::Tuple) =>
                    {
                        path
                    }
                    // A call to anything else is not a place, which type
                    // checking reports.
                    callee => {
                        let callee = self.alloc(callee, callee_range);
                        let args = self.exprs(e.arg_list().into_iter().flat_map(|l| l.args()));
                        let call = self.alloc(Expr::Call { callee, args }, range);
                        return Assignee::Place(call);
                    }
                };
                let args = e.arg_list().into_iter().flat_map(|list| list.args());
                let (elements, rest) = self.assignee_list(args, "tuple struct", places);
                Pat::TupleStruct {
                    path,
                    elements,
                    rest,
                }
            }
            ast::Expr::RecordExpr(e) => self.record_assignee(e, range, places),
            ast::Expr::PathExpr(e) => {
                let Some(path) = e.path() else {
                    return Assignee::Place(self.expr(Some(expr)));
                };
                match self.path_expr(&path) {
                    Expr::Path(PathExpr::Item(path)) if self.names_ctor(&path, CtorShape::Unit) => {
                        let path_range = path.range;
                        Pat::Path(self.alloc(Expr::Path(PathExpr::Item(path)), path_range))
                    }
                    place => return Assignee::Place(self.alloc(place, range)),
                }
            }
            ast::Expr::RangeExpr(e) if e.start().is_none() && e.end().is_none() => {
                let message = "`..` can only be used in destructuring assignments of tuples, slices and tuple structs";
                self.error(range, Code::Place, message);
                Pat::Missing
            }
            _ => return Assignee::Place(self.expr(Some(expr))),
        };
        Assignee::Pat(self.alloc_pat(pat, range))
    }

    /// A part of a left-hand side as a pattern: a place becomes a fresh
    /// binding, assigned to the place afterwards.
    fn assignee_pat(
        &mut self,
        expr: Option<ast::Expr>,
        places: &mut Vec<(LocalId, ExprId)>,
    ) -> PatId {
        let range = expr
            .as_ref()
            .map(|e| e.syntax().text_range())
            .unwrap_or_default();
        match self.assignee(expr, places) {
            Assignee::Pat(pat) => pat,
            Assignee::Place(place) => self.place_binding(place, range, places),
        }
    }

    /// A fresh binding for a place on the left of an assignment.
    fn place_binding(
        &mut self,
        place: ExprId,
        range: TextRange,
        places: &mut Vec<(LocalId, ExprId)>,
    ) -> PatId {
        let annotation = BindingAnnotation {
            by_ref: false,
            mutable: false,
        };
        let local = self.locals.alloc(Local {
            name: Name::new("lhs"),
            mutable: false,
            range,
        });
        self.annotations.insert(local, annotation);
        places.push((local, place));
        let bind = Pat::Bind {
            local,
            annotation,
            subpat: None,
        };
        self.alloc_pat(bind, range)
    }

    /// The elements of a tuple or tuple struct on the left of an assignment,
    /// and where `..` is among them.
    fn assignee_list(
        &mut self,
        exprs: impl Iterator<Item = ast::Expr>,
        what: &str,
        places: &mut Vec<(LocalId, ExprId)>,
    ) -> (Vec<PatId>, Option<usize>) {
        let mut elements = Vec::new();
        let mut rest = None;
        for expr in exprs {
            if is_rest(&expr) {
                if rest.is_some() {
                    let message = format!("`..` can only be used once per {what} pattern");
                    self.error(expr.syntax().text_range(), Code::Pattern, message);
                } else {
                    rest = Some(elements.len());
                }
                continue;
            }
            elements.push(self.assignee_pat(Some(expr), places));
        }
        (elements, rest)
    }

    fn slice_assignee(
        &mut self,
        exprs: impl Iterator<Item = ast::Expr>,
        places: &mut Vec<(LocalId, ExprId)>,
    ) -> Pat {
        let mut prefix = Vec::new();
        let mut rest = None;
        let mut suffix = Vec::new();
        for expr in exprs {
            let range = expr.syntax().text_range();
            if is_rest(&expr) {
                if rest.is_some() {
                    let message = "`..` can only be used once per slice pattern";
                    self.error(range, Code::Pattern, message);
                } else {
                    rest = Some(self.alloc_pat(Pat::Wild, range));
                }
                continue;
            }
            let pat = self.assignee_pat(Some(expr), places);
            match rest {
                Some(_) => suffix.push(pat),
                None => prefix.push(pat),
            }
        }
        Pat::Slice {
            prefix,
            rest,
            suffix,
        }
    }

    fn record_assignee(
        &mut self,
        e: &ast::RecordExpr,
        range: TextRange,
        places: &mut Vec<(LocalId, ExprId)>,
    ) -> Pat {
        let Some(path) = e
            .path()
            .and_then(|path| self.with_types(|types| types.path(&path)))
        else {
            return Pat::Missing;
        };
        let list = e.record_expr_field_list();
        let mut fields = Vec::new();
        for field in list.iter().flat_map(|list| list.fields()) {
            let Some(name) = field.field_name() else {
                continue;
            };
            let field_range = field.syntax().text_range();
            let name = Name::new(name.text());
            let pat = match field.expr() {
                Some(value) => self.assignee_pat(Some(value), places),
                // `S { x, .. } = s` assigns to the local `x`.
                None => {
                    let place = match self.local(&name) {
                        Some(local) => Expr::Path(PathExpr::Local(local)),
                        None => {
                            let path = self.single_name_path(name.clone(), field_range);
                            Expr::Path(PathExpr::Item(path))
                        }
                    };
                    let place = self.alloc(place, field_range);
                    self.place_binding(place, field_range, places)
                }
            };
            fields.push(FieldPat {
                name,
                range: field_range,
                pat,
            });
        }
        let has_rest = list
            .as_ref()
            .is_some_and(|list| list.dotdot_token().is_some());
        if list.as_ref().is_some_and(|list| list.spread().is_some()) {
            let message = "functional record updates are not allowed in destructuring assignments";
            self.error(range, Code::Syntax, message);
        }
        Pat::Struct {
            path,
            fields,
            has_rest,
        }
    }

    /// Whether `path` names a constructor of the given shape (or `Self`, or
    /// something through a type, which type checking resolves), so that on
    /// the left of an assignment it is a pattern rather than a place.
    fn names_ctor(&mut self, path: &Path, shape: CtorShape) -> bool {
        let res = peek_value_path(
            self.env,
            &self.scope,
            path,
            self.path_count as usize,
            self.lifetime_count as usize,
        );
        if res.unresolved_segments > 0 {
            return true;
        }
        let fields = match res.base {
            Res::SelfTy(_) => return true,
            Res::Def(DefId::Struct(id)) => &self.env.hir.structs[id].fields,
            Res::Def(DefId::Variant(id)) => &self.env.hir.variants[id].fields,
            _ => return false,
        };
        matches!(
            (fields, shape),
            (Fields::Unit, CtorShape::Unit) | (Fields::Tuple(_), CtorShape::Tuple)
        )
    }
}

/// Whether `expr` is `..`, which stands for the rest of a tuple or slice.
fn is_rest(expr: &ast::Expr) -> bool {
    matches!(expr, ast::Expr::RangeExpr(e) if e.start().is_none() && e.end().is_none())
}
