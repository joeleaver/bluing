//! Lowering of patterns: bindings and the names a lone identifier may
//! resolve to, references, literals, ranges and paths. Patterns with lists
//! of subpatterns are in `pat_list`.

use bluing_base::{Code, TextRange};
use bluing_syntax::ra_ap_syntax::{
    AstNode,
    ast::{self, HasName, RangeItem},
};

use super::literal::{self, LiteralError};
use super::lower::Lowerer;
use super::{BindingAnnotation, Expr, ExprId, Local, LocalId, Pat, PatId, PathExpr, UnaryOp};
use crate::hir::Fields;
use crate::resolve::{Lookup, Namespace, Res};
use crate::{DefId, Name};

/// Where a pattern stands at the top, which decides whether it may be an
/// or-pattern without parentheses.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TopPat {
    /// A `let` statement.
    Let,
    /// A function parameter.
    Param,
    /// A match arm or a `let` condition, where `a | b` is allowed.
    Alternatives,
}

impl Lowerer<'_, '_> {
    /// Lowers the whole pattern of a `let`, parameter, arm or condition. New
    /// bindings are appended to `bound`; the caller brings them into scope
    /// where the language says they start.
    pub(super) fn top_pat(
        &mut self,
        pat: Option<&ast::Pat>,
        bound: &mut Vec<(Name, LocalId)>,
        top: TopPat,
    ) -> PatId {
        if let Some(ast::Pat::OrPat(or)) = pat
            && or.pats().nth(1).is_some()
        {
            let place = match top {
                TopPat::Let => Some("`let` bindings"),
                TopPat::Param => Some("function parameters"),
                TopPat::Alternatives => None,
            };
            if let Some(place) = place {
                let message = format!("{place} require top-level or-patterns in parentheses");
                self.error(or.syntax().text_range(), Code::Syntax, message);
            }
        }
        self.pat(pat, bound)
    }

    /// Lowers a subpattern.
    pub(super) fn pat(
        &mut self,
        pat: Option<&ast::Pat>,
        bound: &mut Vec<(Name, LocalId)>,
    ) -> PatId {
        let Some(pat) = pat else {
            // A syntax error the parser already reported.
            return self.alloc_pat(Pat::Missing, TextRange::default());
        };
        let range = pat.syntax().text_range();
        let lowered = self.pat_kind(pat, bound);
        self.alloc_pat(lowered, range)
    }

    pub(super) fn alloc_pat(&mut self, pat: Pat, range: TextRange) -> PatId {
        let id = self.pats.alloc(pat);
        self.pat_ranges.insert(id, range);
        id
    }

    pub(super) fn pat_error(&mut self, range: TextRange, code: Code, message: &str) -> Pat {
        self.error(range, code, message);
        Pat::Missing
    }

    fn pat_kind(&mut self, pat: &ast::Pat, bound: &mut Vec<(Name, LocalId)>) -> Pat {
        let range = pat.syntax().text_range();
        match pat {
            ast::Pat::WildcardPat(_) => Pat::Wild,
            ast::Pat::ParenPat(p) => match p.pat() {
                Some(inner) => self.pat_kind(&inner, bound),
                None => Pat::Missing,
            },
            ast::Pat::IdentPat(p) => self.ident_pat(p, bound, false),
            ast::Pat::TuplePat(p) => self.tuple_pat(p, bound),
            ast::Pat::TupleStructPat(p) => self.tuple_struct_pat(p, bound),
            ast::Pat::RecordPat(p) => self.record_pat(p, bound),
            ast::Pat::SlicePat(p) => self.slice_pat(p, bound),
            ast::Pat::OrPat(p) => self.or_pat(p, bound),
            ast::Pat::RefPat(p) => Pat::Ref {
                mutable: p.mut_token().is_some(),
                pat: self.pat(p.pat().as_ref(), bound),
            },
            ast::Pat::LiteralPat(p) => match self.literal_pat_expr(p) {
                Some(expr) => Pat::Lit(expr),
                None => Pat::Missing,
            },
            ast::Pat::RangePat(p) => self.range_pat(p),
            ast::Pat::PathPat(p) => match p
                .path()
                .and_then(|path| self.with_types(|types| types.path(&path)))
            {
                Some(path) => {
                    let range = path.range;
                    Pat::Path(self.alloc(Expr::Path(PathExpr::Item(path)), range))
                }
                None => Pat::Missing,
            },
            ast::Pat::RestPat(_) => {
                self.pat_error(range, Code::Pattern, "`..` patterns are not allowed here")
            }
            ast::Pat::MacroPat(_) => self.pat_error(
                range,
                Code::NotYetSupported,
                "macros in patterns are not supported yet",
            ),
            ast::Pat::ConstBlockPat(_) => self.pat_error(
                range,
                Code::Pattern,
                "`const` blocks cannot be used as patterns",
            ),
            ast::Pat::BoxPat(_)
            | ast::Pat::DerefPat(_)
            | ast::Pat::NotNull(_)
            | ast::Pat::CfgPredPat(_) => self.pat_error(
                range,
                Code::Unsupported,
                "`box`, `deref` and `builtin #` patterns are not supported in Bluing",
            ),
        }
    }

    /// Lowers a binding. With `in_slice`, `name @ ..` binds the rest of a
    /// slice pattern, which the caller places.
    pub(super) fn ident_pat(
        &mut self,
        p: &ast::IdentPat,
        bound: &mut Vec<(Name, LocalId)>,
        in_slice: bool,
    ) -> Pat {
        let range = p.syntax().text_range();
        let Some(name_node) = p.name() else {
            return Pat::Missing;
        };
        let name = Name::new(name_node.text());
        let annotation = BindingAnnotation {
            by_ref: p.ref_token().is_some(),
            mutable: p.mut_token().is_some(),
        };
        let plain = !annotation.by_ref && !annotation.mutable && p.at_token().is_none();
        // An identifier is a new binding unless it names a unit struct, unit
        // variant or constant in scope; those make it a constant pattern. It
        // may not shadow a tuple struct, tuple variant or static, and a
        // binding with `ref`, `mut` or `@` (which cannot be a constant
        // pattern) may not shadow any of them.
        let meaning = if self.hygienic {
            PatternName::Binding
        } else {
            self.pattern_name(&name)
        };
        match meaning {
            PatternName::Binding => {}
            PatternName::Constant(_) if plain => {
                let path = self.single_name_path(name, name_node.syntax().text_range());
                return Pat::Path(self.alloc(Expr::Path(PathExpr::Item(path)), range));
            }
            PatternName::ConstParam if plain => {
                let message = "constant parameters cannot be referenced in patterns";
                return self.pat_error(range, Code::WrongKind, message);
            }
            PatternName::ConstParam => {
                let message = format!("a binding cannot shadow the const parameter `{name}`");
                return self.pat_error(range, Code::WrongKind, &message);
            }
            PatternName::Constant(what) | PatternName::CannotShadow(what) => {
                let message = format!("a binding cannot shadow {what} `{name}`");
                return self.pat_error(range, Code::WrongKind, &message);
            }
        }
        if bound.iter().any(|(n, _)| n == &name) {
            let message =
                format!("identifier `{name}` is bound more than once in the same pattern");
            return self.pat_error(range, Code::Duplicate, &message);
        }
        let local = self.binding_local(&name, annotation, name_node.syntax().text_range());
        bound.push((name, local));
        let subpat = match p.pat() {
            Some(ast::Pat::RestPat(_)) if in_slice => None,
            Some(ast::Pat::RestPat(rest)) => {
                let message = "`..` patterns are not allowed here";
                self.error(rest.syntax().text_range(), Code::Pattern, message);
                None
            }
            Some(sub) => Some(self.pat(Some(&sub), bound)),
            None => None,
        };
        Pat::Bind {
            local,
            annotation,
            subpat,
        }
    }

    /// The local a binding introduces: a new one, or, in a later
    /// alternative of an or-pattern, the one the first alternative bound.
    pub(super) fn binding_local(
        &mut self,
        name: &Name,
        annotation: BindingAnnotation,
        range: TextRange,
    ) -> LocalId {
        if let Some(&(_, local, first)) = self.or_reuse.iter().rev().find(|(n, ..)| n == name) {
            if first != annotation {
                let message = format!(
                    "variable `{name}` is bound inconsistently across alternatives separated by `|`"
                );
                self.error(range, Code::Pattern, message);
            }
            return local;
        }
        let local = self.locals.alloc(Local {
            name: name.clone(),
            mutable: annotation.mutable && !annotation.by_ref,
            range,
        });
        self.annotations.insert(local, annotation);
        local
    }

    /// What a lone name in a pattern refers to.
    fn pattern_name(&self, name: &Name) -> PatternName {
        let is_const_param = self.scope.generics.iter().any(|(_, generics)| {
            generics.params.iter().any(|param| {
                &param.name == name
                    && matches!(param.kind, crate::hir::GenericParamKind::Const { .. })
            })
        });
        if is_const_param {
            return PatternName::ConstParam;
        }
        let module = self.scope.module;
        match self
            .env
            .lookup_lexical(module, name, Namespace::Values, true, false)
        {
            Lookup::Found(Res::Def(def)) => match def {
                DefId::Const(_) => PatternName::Constant("a constant"),
                DefId::Static(_) => PatternName::CannotShadow("a static"),
                DefId::Struct(id) => match self.env.hir.structs[id].fields {
                    Fields::Unit => PatternName::Constant("a unit struct"),
                    _ => PatternName::CannotShadow("a tuple struct"),
                },
                DefId::Variant(id) => match self.env.hir.variants[id].fields {
                    Fields::Unit => PatternName::Constant("a unit variant"),
                    _ => PatternName::CannotShadow("a tuple variant"),
                },
                _ => PatternName::Binding,
            },
            _ => PatternName::Binding,
        }
    }

    /// A literal pattern as an expression: the literal, negated if written
    /// with `-`.
    fn literal_pat_expr(&mut self, p: &ast::LiteralPat) -> Option<ExprId> {
        let lit = p.literal()?;
        let lit_range = lit.syntax().text_range();
        let lowered = match literal::lower(&lit) {
            Ok(lit) => Expr::Literal(lit),
            Err(LiteralError::Reported) => Expr::Missing,
            Err(LiteralError::Error(code, message)) => {
                self.error(lit_range, code, message);
                Expr::Missing
            }
        };
        let expr = self.alloc(lowered, lit_range);
        if p.minus_token().is_none() {
            return Some(expr);
        }
        let negated = Expr::Unary {
            op: UnaryOp::Neg,
            expr,
        };
        Some(self.alloc(negated, p.syntax().text_range()))
    }

    fn range_pat(&mut self, p: &ast::RangePat) -> Pat {
        let range = p.syntax().text_range();
        let inclusive = matches!(p.op_kind(), Some(ast::RangeOp::Inclusive));
        if inclusive && p.end().is_none() {
            let message = "inclusive range patterns must have an end (`..=end`)";
            return self.pat_error(range, Code::Pattern, message);
        }
        let start = p.start().map(|bound| self.range_bound(&bound));
        let end = p.end().map(|bound| self.range_bound(&bound));
        match (start, end) {
            (Some(None), _) | (_, Some(None)) => Pat::Missing,
            (start, end) => Pat::Range {
                start: start.flatten(),
                end: end.flatten(),
                inclusive,
            },
        }
    }

    /// A bound of a range pattern, which is a literal or a path to a
    /// constant. `None` after reporting an error.
    fn range_bound(&mut self, bound: &ast::Pat) -> Option<ExprId> {
        let range = bound.syntax().text_range();
        let path = match bound {
            ast::Pat::LiteralPat(p) => return self.literal_pat_expr(p),
            ast::Pat::PathPat(p) => p
                .path()
                .and_then(|path| self.with_types(|types| types.path(&path)))?,
            ast::Pat::IdentPat(p)
                if p.ref_token().is_none() && p.mut_token().is_none() && p.pat().is_none() =>
            {
                let name = p.name()?;
                self.single_name_path(Name::new(name.text()), name.syntax().text_range())
            }
            _ => {
                let message = "range pattern bounds must be literals or paths to constants";
                self.error(range, Code::Pattern, message);
                return None;
            }
        };
        Some(self.alloc(Expr::Path(PathExpr::Item(path)), range))
    }
}

/// What a lone name in a pattern refers to; the string describes it.
enum PatternName {
    Binding,
    /// Something a plain name pattern would match as a constant.
    Constant(&'static str),
    /// A const generic parameter, which patterns cannot use.
    ConstParam,
    /// Something no binding may shadow.
    CannotShadow(&'static str),
}
