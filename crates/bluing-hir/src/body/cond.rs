//! Lowering of conditional control flow: `if` and `while` with let chains,
//! and `match` with guards.

use bluing_base::{Code, TextRange};
use bluing_syntax::ra_ap_syntax::{
    AstNode,
    ast::{self, HasLoopBody},
};

use super::control::TargetKind;
use super::lower::{Lowered, Lowerer, label_name};
use super::pat::TopPat;
use super::{BinaryOp, Block, Expr, ExprId, LogicOp, LoopSource, MatchArm, Stmt};

impl Lowerer<'_, '_> {
    pub(super) fn if_expr(&mut self, e: &ast::IfExpr) -> Lowered {
        // Bindings of the condition's `let`s are in scope in the `then`
        // branch only.
        self.local_scopes.push(Vec::new());
        let condition = self.condition(e.condition());
        let then_branch = self.block_opt(e.then_branch());
        self.local_scopes.pop();
        let else_branch = e.else_branch().map(|branch| match branch {
            ast::ElseBranch::Block(block) => self.block_expr(&block),
            ast::ElseBranch::IfExpr(nested) => {
                let range = nested.syntax().text_range();
                let lowered = self.if_expr(&nested);
                self.finish(lowered, range)
            }
        });
        Lowered::New(Expr::If {
            condition,
            then_branch,
            else_branch,
        })
    }

    pub(super) fn while_expr(&mut self, e: &ast::WhileExpr, range: TextRange) -> Lowered {
        self.local_scopes.push(Vec::new());
        let condition = self.condition(e.condition());
        let label = label_name(e.label());
        let (target, body) = self.with_target(label, TargetKind::While, |this| {
            this.block_opt(e.loop_body())
        });
        self.local_scopes.pop();
        // `loop { if condition { body } else { break } }`, as in rustc,
        // whose `break` is a statement without a semicolon (so it is
        // coerced to `()`).
        let break_expr = self.alloc(
            Expr::Break {
                target,
                value: None,
            },
            range,
        );
        let else_block = Block {
            stmts: vec![Stmt::Expr {
                expr: break_expr,
                has_semi: false,
            }],
            tail: None,
            target: None,
            is_unsafe: false,
        };
        let else_branch = self.alloc(Expr::Block(else_block), range);
        let if_expr = self.alloc(
            Expr::If {
                condition,
                then_branch: body,
                else_branch: Some(else_branch),
            },
            range,
        );
        let loop_body = Block {
            stmts: Vec::new(),
            tail: Some(if_expr),
            target: None,
            is_unsafe: false,
        };
        let loop_body = self.alloc(Expr::Block(loop_body), range);
        let lowered = Expr::Loop {
            body: loop_body,
            target,
            source: LoopSource::While,
        };
        self.finish_target(target, lowered, range)
    }

    /// Lowers the condition of `if`, `while` or a match guard: an
    /// expression, a `let`, or a chain of them joined by `&&`. Each `let`
    /// binds its names into the innermost scope, for the conditions after it
    /// and the code the condition guards.
    fn condition(&mut self, condition: Option<ast::Expr>) -> ExprId {
        let Some(condition) = condition else {
            return self.expr(None);
        };
        let range = condition.syntax().text_range();
        match &condition {
            ast::Expr::LetExpr(e) => {
                // The scrutinee cannot see the bindings of its pattern.
                let scrutinee = self.expr(e.expr());
                let mut bound = Vec::new();
                let pat = self.top_pat(e.pat().as_ref(), &mut bound, TopPat::Alternatives);
                for (name, local) in bound {
                    self.bind(name, local);
                }
                self.alloc(Expr::Let { pat, scrutinee }, range)
            }
            ast::Expr::BinExpr(e)
                if e.op_kind() == Some(ast::BinaryOp::LogicOp(ast::LogicOp::And)) =>
            {
                let lhs = self.condition(e.lhs());
                let rhs = self.condition(e.rhs());
                let op = BinaryOp::Logic(LogicOp::And);
                self.alloc(Expr::Binary { op, lhs, rhs }, range)
            }
            _ => self.expr(Some(condition)),
        }
    }

    /// A `let` anywhere but in a condition. The parser reports most of
    /// these; it accepts a parenthesized `let` in a condition, which Rust
    /// rejects too.
    pub(super) fn misplaced_let(&mut self, e: &ast::LetExpr, range: TextRange) -> Expr {
        let mut node = e.syntax().clone();
        while let Some(parent) = node.parent() {
            let is_and = ast::BinExpr::cast(parent.clone()).is_some_and(|bin| {
                bin.op_kind() == Some(ast::BinaryOp::LogicOp(ast::LogicOp::And))
            });
            if !(ast::ParenExpr::can_cast(parent.kind()) || is_and) {
                if ast::IfExpr::can_cast(parent.kind())
                    || ast::WhileExpr::can_cast(parent.kind())
                    || ast::MatchGuard::can_cast(parent.kind())
                {
                    let message = "expected expression, found `let` statement: a `let` in a condition cannot be in parentheses";
                    self.error(range, Code::Syntax, message);
                }
                break;
            }
            node = parent;
        }
        Expr::Missing
    }

    pub(super) fn match_expr(&mut self, e: &ast::MatchExpr) -> Lowered {
        let scrutinee = self.expr(e.expr());
        let mut arms = Vec::new();
        for arm in e.match_arm_list().iter().flat_map(|list| list.arms()) {
            self.local_scopes.push(Vec::new());
            let mut bound = Vec::new();
            let pat = self.top_pat(arm.pat().as_ref(), &mut bound, TopPat::Alternatives);
            for (name, local) in bound {
                self.bind(name, local);
            }
            let guard = arm.guard().map(|guard| self.condition(guard.condition()));
            let body = self.expr(arm.expr());
            self.local_scopes.pop();
            arms.push(MatchArm {
                pat,
                guard,
                body,
                range: arm.syntax().text_range(),
            });
        }
        Lowered::New(Expr::Match { scrutinee, arms })
    }
}
