//! Visiting the parts of a body: the expressions directly inside an
//! expression, and the patterns directly inside a pattern.

use super::{Body, Expr, ExprId, Pat, PatId, Stmt};

impl Body {
    /// Calls `f` with each expression directly inside `expr`, in source
    /// order (a block's statements, then its tail).
    pub fn walk_child_exprs(&self, expr: ExprId, mut f: impl FnMut(ExprId)) {
        match &self.exprs[expr] {
            Expr::Missing
            | Expr::Literal(_)
            | Expr::Path(_)
            | Expr::Continue { .. }
            | Expr::Return(None)
            | Expr::Break { value: None, .. } => {}
            Expr::Block(block) => {
                for stmt in &block.stmts {
                    match stmt {
                        Stmt::Let {
                            init, else_branch, ..
                        } => {
                            init.iter().for_each(|&e| f(e));
                            else_branch.iter().for_each(|&e| f(e));
                        }
                        Stmt::Expr { expr, .. } => f(*expr),
                    }
                }
                block.tail.iter().for_each(|&e| f(e));
            }
            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => {
                f(*condition);
                f(*then_branch);
                else_branch.iter().for_each(|&e| f(e));
            }
            Expr::Let { scrutinee, .. } => f(*scrutinee),
            Expr::Match { scrutinee, arms } => {
                f(*scrutinee);
                for arm in arms {
                    arm.guard.iter().for_each(|&e| f(e));
                    f(arm.body);
                }
            }
            Expr::Loop { body, .. } => f(*body),
            Expr::Break {
                value: Some(value), ..
            }
            | Expr::Return(Some(value)) => f(*value),
            Expr::Call { callee, args } => {
                f(*callee);
                args.iter().for_each(|&e| f(e));
            }
            Expr::MethodCall { receiver, args, .. } => {
                f(*receiver);
                args.iter().for_each(|&e| f(e));
            }
            Expr::Field { base, .. } => f(*base),
            Expr::Struct { fields, base, .. } => {
                fields.iter().for_each(|field| f(field.value));
                base.iter().for_each(|&e| f(e));
            }
            Expr::Tuple(elements) | Expr::Array(elements) => elements.iter().for_each(|&e| f(e)),
            Expr::Repeat { value, count } => {
                f(*value);
                f(*count);
            }
            Expr::Index { base, index } => {
                f(*base);
                f(*index);
            }
            Expr::Ref { expr, .. } | Expr::Cast { expr, .. } | Expr::Unary { expr, .. } => f(*expr),
            Expr::Binary { lhs, rhs, .. }
            | Expr::Assign { lhs, rhs }
            | Expr::CompoundAssign { lhs, rhs, .. } => {
                f(*lhs);
                f(*rhs);
            }
        }
    }

    /// Calls `f` with each pattern directly inside `pat`.
    pub fn walk_child_pats(&self, pat: PatId, mut f: impl FnMut(PatId)) {
        match &self.pats[pat] {
            Pat::Missing
            | Pat::Wild
            | Pat::Path(_)
            | Pat::Lit(_)
            | Pat::Range { .. }
            | Pat::Bind { subpat: None, .. } => {}
            Pat::Bind {
                subpat: Some(sub), ..
            }
            | Pat::Ref { pat: sub, .. } => f(*sub),
            Pat::Tuple { elements, .. } | Pat::TupleStruct { elements, .. } => {
                elements.iter().for_each(|&p| f(p))
            }
            Pat::Struct { fields, .. } => fields.iter().for_each(|field| f(field.pat)),
            Pat::Slice {
                prefix,
                rest,
                suffix,
            } => {
                prefix.iter().for_each(|&p| f(p));
                rest.iter().for_each(|&p| f(p));
                suffix.iter().for_each(|&p| f(p));
            }
            Pat::Or(alternatives) => alternatives.iter().for_each(|&p| f(p)),
        }
    }
}
