//! Blocks, statements and control flow, including whether control can reach
//! the end of an expression (divergence).

use bluing_base::Code;
use bluing_hir::body::{Block, BreakTarget, ExprId, LoopSource, Stmt};
use bluing_ty::lower::{LowerCtx, PathSource, Placeholder, RegionMode};
use bluing_ty::ty::{Ty, TyKind};

use crate::coerce::CoerceMany;
use crate::fn_ctxt::{Breakable, Expectation, FnCtxt};

impl FnCtxt<'_, '_> {
    /// Checks block expression `expr`. As in rustc, the block's value (its
    /// tail, or the `()` of a block without one, and for a labeled block
    /// the values of its `break`s) coerces to the expected type inside the
    /// block, so the tail is the coercion site.
    pub fn check_block(&mut self, expr: ExprId, block: &Block, expected: Expectation) -> Ty {
        let outer_unsafe = self.in_unsafe;
        self.in_unsafe |= block.is_unsafe;
        let outer = std::mem::replace(&mut self.diverges, false);
        let coerce = CoerceMany::new(self, expected.only_has_type());
        let mut coerce = match block.target {
            Some(target) => {
                self.breakables.push(Breakable {
                    target,
                    coerce: Some(coerce),
                    may_break: false,
                });
                None
            }
            None => Some(coerce),
        };
        for stmt in &block.stmts {
            self.check_stmt(stmt);
        }
        let tail_ty = block.tail.map(|tail| self.check_expr_with(tail, expected));
        let mut may_break = false;
        if block.target.is_some() {
            let breakable = self.breakables.pop().expect("pushed above");
            may_break = breakable.may_break;
            coerce = breakable.coerce;
        }
        let mut coerce = coerce.expect("blocks collect their value");
        match (block.tail, tail_ty) {
            (Some(tail), Some(ty)) => {
                let range = self.expr_range(tail);
                coerce.push(self, Some(tail), ty, range);
            }
            // Without a tail, a block whose end is reached has the value
            // `()`; one that always diverges has none.
            _ if !self.diverges => {
                let unit = self.cx.interner.unit();
                let range = self.expr_range(expr);
                coerce.push(self, None, unit, range);
            }
            _ => {}
        }
        // A `break` out of the block reaches its end.
        self.diverges = outer || (self.diverges && !may_break);
        self.in_unsafe = outer_unsafe;
        coerce.complete(self)
    }

    fn check_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Expr { expr, has_semi } => {
                if *has_semi {
                    self.check_expr(*expr);
                } else {
                    // A block-like expression used as a statement must be `()`.
                    let unit = self.cx.interner.unit();
                    let ty = self.check_expr_with(*expr, Expectation::Has(unit));
                    self.coerce(*expr, ty, unit);
                }
            }
            Stmt::Let {
                pat,
                ty,
                init,
                else_branch,
                ..
            } => {
                let declared = ty.as_ref().map(|ty| self.lower_body_ty(ty));
                let init_ty = init.map(|init| match declared {
                    Some(declared) => {
                        let ty = self.check_expr_with(init, Expectation::Has(declared));
                        self.coerce(init, ty, declared);
                        declared
                    }
                    None => self.check_expr(init),
                });
                let ty = match declared.or(init_ty) {
                    Some(ty) => ty,
                    None => self.new_var(),
                };
                self.check_pat_top(*pat, ty);
                if let Some(else_branch) = *else_branch {
                    let outer = self.diverges;
                    let else_ty = self.check_expr(else_branch);
                    // The block's type must be `!` (an unknown one becomes it).
                    let never = self.intern(TyKind::Never);
                    if !self.unify(else_ty, never) && !matches!(self.kind(else_ty), TyKind::Error) {
                        let range = self.expr_range(else_branch);
                        let message = format!(
                            "`else` clause of `let...else` does not diverge: expected `!`, found `{}`",
                            self.display(else_ty)
                        );
                        self.error(range, Code::TypeMismatch, message);
                    }
                    self.diverges = outer;
                }
            }
        }
    }

    /// Lowers a type written in the body, where `_` is inferred.
    pub fn lower_body_ty(&mut self, ty: &bluing_hir::hir::TypeRef) -> Ty {
        let infer = &mut self.infer;
        let mut fresh = |interner: &mut bluing_ty::ty::Interner| infer.new_ty_var(interner);
        let mut cx = LowerCtx::new(
            self.body.file,
            PathSource::Body(self.body),
            Some(&self.generics),
            RegionMode::Erased,
            Placeholder::Infer(&mut fresh),
        );
        let lowered = self.cx.lower_ty(&mut cx, ty);
        let lowered = self.normalize(lowered, ty.range);
        self.register_wf(lowered, ty.range);
        lowered
    }

    pub fn check_if(
        &mut self,
        condition: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
        expected: Expectation,
    ) -> Ty {
        let bool_ty = self.cx.interner.bool();
        let condition_ty = self.check_expr_with(condition, Expectation::Has(bool_ty));
        self.coerce(condition, condition_ty, bool_ty);
        let condition_diverges = std::mem::replace(&mut self.diverges, false);
        match else_branch {
            None => {
                // Without `else`, the `then` branch must be `()`.
                let unit = self.cx.interner.unit();
                let then_ty = self.check_expr_with(then_branch, Expectation::Has(unit));
                self.coerce(then_branch, then_ty, unit);
                self.diverges = condition_diverges;
                unit
            }
            Some(else_branch) => {
                let mut coerce = CoerceMany::new(self, expected.only_has_type());
                let expected = self.adjust_for_branches(expected);
                let then_ty = self.check_expr_with(then_branch, expected);
                let then_diverges = std::mem::replace(&mut self.diverges, false);
                let range = self.expr_range(then_branch);
                coerce.push(self, Some(then_branch), then_ty, range);
                let else_ty = self.check_expr_with(else_branch, expected);
                let else_diverges = self.diverges;
                let range = self.expr_range(else_branch);
                coerce.push(self, Some(else_branch), else_ty, range);
                self.diverges = condition_diverges || (then_diverges && else_diverges);
                coerce.complete(self)
            }
        }
    }

    pub fn check_loop(
        &mut self,
        body: ExprId,
        target: BreakTarget,
        source: LoopSource,
        expected: Expectation,
    ) -> Ty {
        let outer = self.diverges;
        // Only a `loop` gives `break` a value; a `while` loop is `()`.
        let coerce = match source {
            LoopSource::Loop => Some(CoerceMany::new(self, expected.only_has_type())),
            LoopSource::While => None,
        };
        self.breakables.push(Breakable {
            target,
            coerce,
            may_break: false,
        });
        self.check_unit_body(body);
        let breakable = self.breakables.pop().expect("pushed above");
        // Without a `break`, control never leaves the loop.
        self.diverges = outer || !breakable.may_break;
        if !breakable.may_break {
            return self.intern(TyKind::Never);
        }
        match breakable.coerce {
            Some(coerce) => coerce.complete(self),
            None => self.cx.interner.unit(),
        }
    }

    fn check_unit_body(&mut self, body: ExprId) {
        let unit = self.cx.interner.unit();
        let ty = self.check_expr_with(body, Expectation::Has(unit));
        self.coerce(body, ty, unit);
    }

    pub fn check_break(&mut self, expr: ExprId, target: BreakTarget, value: Option<ExprId>) -> Ty {
        let index = self
            .breakables
            .iter()
            .rposition(|b| b.target == target)
            .expect("lowering resolved the break target to an enclosing loop or block");
        let coerce = self.breakables[index].coerce.take();
        if let Some(mut coerce) = coerce {
            let expected = Expectation::Has(coerce.target());
            match value {
                Some(value) => {
                    let ty = self.check_expr_with(value, expected);
                    let range = self.expr_range(value);
                    coerce.push(self, Some(value), ty, range);
                }
                None => {
                    let unit = self.cx.interner.unit();
                    let range = self.expr_range(expr);
                    coerce.push(self, None, unit, range);
                }
            }
            self.breakables[index].coerce = Some(coerce);
        }
        self.breakables[index].may_break = true;
        self.intern(TyKind::Never)
    }

    pub fn check_return(&mut self, expr: ExprId, value: Option<ExprId>) -> Ty {
        if let Some(ret) = self.ret_ty {
            match value {
                Some(value) => {
                    let ty = self.check_expr_with(value, Expectation::Has(ret));
                    self.coerce(value, ty, ret);
                }
                None => {
                    let unit = self.cx.interner.unit();
                    let range = self.expr_range(expr);
                    self.demand_eq(range, ret, unit);
                }
            }
        } else if let Some(value) = value {
            // `return` outside a function was reported by lowering.
            self.check_expr(value);
        }
        self.intern(TyKind::Never)
    }
}
