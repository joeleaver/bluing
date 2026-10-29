//! Expressions built into a destination place.

use crate::mir::Spanned;
use bluing_base::TextRange;
use bluing_hir::body::LogicOp;
use bluing_ty::ty::Mutability;

use super::{Category, RvalueFunc};
use crate::build::matches::DeclareLetBindings;
use crate::build::{BlockAnd, BlockAndExt, Builder, unpack};
use crate::mir::{
    AggregateKind, BasicBlock, BorrowKind, CallSource, Constant, ConstantValue, MutBorrowKind,
    Place, PlaceElem, RawPtrKind, Rvalue, SourceInfo, TerminatorKind, UnwindAction, WithRetag,
};
use crate::thir::{AdtExpr, BorrowKind as ThirBorrowKind, ExprId, ExprKind, LintLevel};

impl Builder<'_, '_> {
    /// Builds `expr`, writing its value to `destination`.
    pub(in crate::build) fn expr_into_dest(
        &mut self,
        destination: Place,
        mut block: BasicBlock,
        expr_id: ExprId,
    ) -> BlockAnd<()> {
        let expr = &self.thir.exprs[expr_id];
        let (ty, range) = (expr.ty, expr.range);
        match &expr.kind {
            &ExprKind::Scope {
                scope,
                value,
                lint_level,
            } => self.in_scope(scope, lint_level, |this| {
                this.expr_into_dest(destination, block, value)
            }),
            &ExprKind::Block { block: thir_block } => {
                self.ast_block(destination, block, thir_block)
            }
            ExprKind::Match { scrutinee, arms } => {
                let arms = arms.clone();
                self.match_expr(destination, block, *scrutinee, &arms, range)
            }
            &ExprKind::If {
                then_scope,
                condition,
                then_branch,
                else_branch,
            } => {
                let condition_scope = self.local_scope();
                let then_range = self.thir.exprs[then_branch].range;
                let then_and_else = self.in_scope(then_scope, LintLevel::Inherited, |this| {
                    // An `if let` (not a let chain) gets a source scope for
                    // its variables.
                    let source_info = if this.is_let(condition) {
                        let variable_scope =
                            this.new_source_scope(then_range, LintLevel::Inherited);
                        this.source_scope = variable_scope;
                        SourceInfo {
                            range: then_range,
                            scope: variable_scope,
                        }
                    } else {
                        this.source_info(then_range)
                    };
                    let (then_block, else_block) = this.in_if_then_scope(condition_scope, |this| {
                        let then_block = this
                            .then_else_break(
                                block,
                                condition,
                                Some(condition_scope),
                                source_info,
                                DeclareLetBindings::Yes,
                            )
                            .into_block();
                        this.expr_into_dest(destination.clone(), then_block, then_branch)
                    });
                    then_block.and(else_block)
                });
                let then_block;
                let mut else_block = unpack!(then_block = then_and_else);
                match else_branch {
                    Some(else_branch) => {
                        else_block = self
                            .expr_into_dest(destination, else_block, else_branch)
                            .into_block();
                    }
                    None => {
                        // An `if` without `else` is `()`.
                        let unit = self.cx.interner.unit();
                        let end = TextRange::new(range.end(), range.end());
                        self.cfg.push_assign_unit(
                            else_block,
                            self.source_info(end),
                            destination,
                            unit,
                        );
                    }
                }
                let join = self.cfg.start_new_block();
                self.cfg.goto(then_block, self.source_info(range), join);
                self.cfg.goto(else_block, self.source_info(range), join);
                join.unit()
            }
            ExprKind::Let { .. } => {
                unreachable!("a `let` expression is only in a condition or guard")
            }
            &ExprKind::NeverToAny { source } => {
                let is_call = matches!(self.thir.exprs[source].kind, ExprKind::Call { .. });
                // The value of type `!` is still evaluated (it may be a
                // constant).
                let scope = self.local_scope();
                unpack!(block = self.as_temp(block, Some(scope), source, Mutability::Mut));
                if is_call {
                    // The call's own block is unreachable already.
                    block.unit()
                } else {
                    self.cfg
                        .terminate(block, self.source_info(range), TerminatorKind::Unreachable);
                    self.cfg.start_new_block().unit()
                }
            }
            &ExprKind::LogicalOp { op, lhs, rhs } => {
                let condition_scope = self.local_scope();
                let source_info = self.source_info(range);
                let (then_block, else_block) = self.in_if_then_scope(condition_scope, |this| {
                    this.then_else_break(
                        block,
                        lhs,
                        Some(condition_scope),
                        source_info,
                        DeclareLetBindings::LetNotPermitted,
                    )
                });
                let (short_circuit, continuation, constant) = match op {
                    LogicOp::And => (else_block, then_block, false),
                    LogicOp::Or => (then_block, else_block, true),
                };
                let bool_ty = self.cx.interner.bool();
                self.cfg.push_assign_constant(
                    short_circuit,
                    self.source_info(range),
                    destination.clone(),
                    Constant {
                        ty: bool_ty,
                        value: ConstantValue::Scalar(u128::from(constant)),
                    },
                );
                let rhs_block = self
                    .expr_into_dest(destination, continuation, rhs)
                    .into_block();
                let target = self.cfg.start_new_block();
                self.cfg.goto(rhs_block, self.source_info(range), target);
                self.cfg
                    .goto(short_circuit, self.source_info(range), target);
                target.unit()
            }
            &ExprKind::Loop { body } => {
                // A false unwind edge from the loop head makes borrow
                // checking consider unwinding from the body, even one that
                // cannot panic.
                let loop_block = self.cfg.start_new_block();
                self.cfg.goto(block, self.source_info(range), loop_block);
                self.in_breakable_scope(Some(loop_block), destination, move |this| {
                    let body_block = this.cfg.start_new_block();
                    this.cfg.terminate(
                        loop_block,
                        this.source_info(range),
                        TerminatorKind::FalseUnwind {
                            real_target: body_block,
                            unwind: UnwindAction::Continue,
                        },
                    );
                    this.diverge_from(loop_block);
                    // The body's value is `()`.
                    let unit = this.unit_temp();
                    let body_end = this.expr_into_dest(unit, body_block, body).into_block();
                    this.cfg.goto(body_end, this.source_info(range), loop_block);
                    // A loop is left only by `break`.
                    None
                })
            }
            ExprKind::Call {
                fun,
                args,
                from_hir_call,
            } => {
                let (fun, args, from_hir_call) = (*fun, args.clone(), *from_hir_call);
                let func = unpack!(block = self.as_local_operand(block, fun));
                let args: Vec<_> = args
                    .into_iter()
                    .map(|arg| Spanned {
                        node: unpack!(block = self.as_local_call_operand(block, arg)),
                        range: self.thir.exprs[arg].range,
                    })
                    .collect();
                let success = self.cfg.start_new_block();
                self.record_operands_moved(args.iter().map(|arg| &arg.node));
                self.cfg.terminate(
                    block,
                    self.source_info(range),
                    TerminatorKind::Call {
                        func,
                        args,
                        destination,
                        target: Some(success),
                        unwind: UnwindAction::Continue,
                        source: if from_hir_call {
                            CallSource::Normal
                        } else {
                            CallSource::OverloadedOperator
                        },
                    },
                );
                self.diverge_from(block);
                success.unit()
            }
            &ExprKind::Use { source } => self.expr_into_dest(destination, block, source),
            &ExprKind::Borrow { kind, arg } => {
                let place = match kind {
                    ThirBorrowKind::Shared => unpack!(block = self.as_read_only_place(block, arg)),
                    ThirBorrowKind::Mut { .. } => unpack!(block = self.as_place(block, arg)),
                };
                let kind = match kind {
                    ThirBorrowKind::Shared => BorrowKind::Shared,
                    ThirBorrowKind::Mut { two_phase } => BorrowKind::Mut {
                        kind: if two_phase {
                            MutBorrowKind::TwoPhaseBorrow
                        } else {
                            MutBorrowKind::Default
                        },
                    },
                };
                self.cfg.push_assign(
                    block,
                    self.source_info(range),
                    destination,
                    Rvalue::Ref(kind, place),
                );
                block.unit()
            }
            &ExprKind::RawBorrow { mutability, arg } => {
                let (place, kind) = match mutability {
                    Mutability::Not => (
                        unpack!(block = self.as_read_only_place(block, arg)),
                        RawPtrKind::Const,
                    ),
                    Mutability::Mut => {
                        (unpack!(block = self.as_place(block, arg)), RawPtrKind::Mut)
                    }
                };
                self.cfg.push_assign(
                    block,
                    self.source_info(range),
                    destination,
                    Rvalue::RawPtr(kind, place),
                );
                block.unit()
            }
            ExprKind::Adt(adt) => {
                let adt: &AdtExpr = adt;
                self.adt_into_dest(destination, block, adt, range)
            }
            ExprKind::Assign { .. } | ExprKind::AssignOp { .. } => {
                block = self.stmt_expr(block, expr_id, None).into_block();
                let unit = self.cx.interner.unit();
                self.cfg
                    .push_assign_unit(block, self.source_info(range), destination, unit);
                block.unit()
            }
            ExprKind::Continue { .. } | ExprKind::Break { .. } | ExprKind::Return { .. } => {
                // Of type `!`: nothing to assign.
                self.stmt_expr(block, expr_id, None)
            }
            ExprKind::VarRef { .. } => {
                let place = unpack!(block = self.as_place(block, expr_id));
                let operand = self.consume_by_copy_or_move(place);
                self.cfg.push_assign(
                    block,
                    self.source_info(range),
                    destination,
                    Rvalue::Use(operand, WithRetag::Yes),
                );
                block.unit()
            }
            ExprKind::Index { .. } | ExprKind::Deref { .. } | ExprKind::Field { .. } => {
                // rustc declares a temporary of the value's type when the
                // destination is a projection, to check the type is sized.
                if !destination.projection.is_empty() {
                    self.temp(ty, range);
                }
                let place = unpack!(block = self.as_place(block, expr_id));
                let operand = self.consume_by_copy_or_move(place);
                self.cfg.push_assign(
                    block,
                    self.source_info(range),
                    destination,
                    Rvalue::Use(operand, WithRetag::Yes),
                );
                block.unit()
            }
            kind => {
                debug_assert!(!matches!(
                    Category::of(kind),
                    Some(Category::Rvalue(RvalueFunc::Into) | Category::Place)
                ));
                let rvalue = unpack!(block = self.as_local_rvalue(block, expr_id));
                self.cfg
                    .push_assign(block, self.source_info(range), destination, rvalue);
                block.unit()
            }
        }
    }

    /// A struct or variant value: the fields written, in the order
    /// written, then those of the base (`..base`), read from it.
    fn adt_into_dest(
        &mut self,
        destination: Place,
        mut block: BasicBlock,
        adt: &AdtExpr,
        range: TextRange,
    ) -> BlockAnd<()> {
        let scope = self.local_scope();
        let mut written = Vec::new();
        for field in &adt.fields {
            let operand = unpack!(
                block = self.as_operand(
                    block,
                    Some(scope),
                    field.expr,
                    super::as_operand::NeedsTemporary::Maybe
                )
            );
            written.push((field.index, operand));
        }
        let operands = match &adt.base {
            None => {
                written.sort_by_key(|(index, _)| *index);
                written.into_iter().map(|(_, operand)| operand).collect()
            }
            Some(base) => {
                let place = unpack!(block = self.as_place(block, base.base));
                let mut operands = Vec::new();
                for (index, &field_ty) in base.field_tys.iter().enumerate() {
                    match written.iter().position(|(written, _)| *written == index) {
                        Some(position) => operands.push(written[position].1.clone()),
                        None => {
                            let field = place.project(PlaceElem::Field(index, field_ty));
                            operands.push(self.consume_by_copy_or_move(field));
                        }
                    }
                }
                operands
            }
        };
        let kind = AggregateKind::Adt {
            adt: adt.adt,
            variant: adt.variant,
            substs: adt.substs,
        };
        self.cfg.push_assign(
            block,
            self.source_info(range),
            destination,
            Rvalue::Aggregate(Box::new(kind), operands),
        );
        block.unit()
    }

    /// Whether `expr` is a `let`, perhaps in scopes: an `if let`.
    fn is_let(&self, expr: ExprId) -> bool {
        match self.thir.exprs[expr].kind {
            ExprKind::Let { .. } => true,
            ExprKind::Scope { value, .. } => self.is_let(value),
            _ => false,
        }
    }
}
