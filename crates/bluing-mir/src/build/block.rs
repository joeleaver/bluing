//! Blocks and their statements.

use super::matches::{DeclareLetBindings, ScheduleDrops};
use super::{BlockAnd, BlockAndExt, Builder, ForGuard, unpack};
use crate::mir::{BasicBlock, Place, TerminatorKind};
use crate::thir::{BlockId, LintLevel, Stmt};

impl Builder<'_, '_> {
    /// Builds the block `thir_block` into `destination`.
    pub(super) fn ast_block(
        &mut self,
        destination: Place,
        block: BasicBlock,
        thir_block: BlockId,
    ) -> BlockAnd<()> {
        let data = &self.thir.blocks[thir_block];
        let (region_scope, targeted_by_break) = (data.scope, data.targeted_by_break);
        self.in_scope(region_scope, LintLevel::Inherited, move |this| {
            if targeted_by_break {
                this.in_breakable_scope(None, destination.clone(), |this| {
                    Some(this.ast_block_stmts(destination, block, thir_block))
                })
            } else {
                this.ast_block_stmts(destination, block, thir_block)
            }
        })
    }

    /// The statements of a block, then its tail into `destination`. Each
    /// `let` starts a scope for the rest of the block, where its bindings
    /// live, and a source scope from where they are visible; they all end
    /// with the block.
    fn ast_block_stmts(
        &mut self,
        destination: Place,
        mut block: BasicBlock,
        thir_block: BlockId,
    ) -> BlockAnd<()> {
        let thir = self.thir;
        let data = &thir.blocks[thir_block];
        let mut let_scope_stack = Vec::new();
        let outer_source_scope = self.source_scope;
        let source_info = self.source_info(data.range);
        // The scope `let ... else` breaks out of when the pattern does not
        // match: so even extended temporaries are dropped.
        let mut last_remainder_scope = data.scope;
        for &stmt in &data.stmts {
            match &thir.stmts[stmt] {
                &Stmt::Expr { scope, expr } => {
                    block = self
                        .in_scope(scope, LintLevel::Inherited, |this| {
                            this.stmt_expr(block, expr, Some(scope))
                        })
                        .into_block();
                }
                Stmt::Let {
                    remainder_scope,
                    init_scope,
                    pattern,
                    initializer: Some(initializer),
                    else_block: Some(else_block),
                    lint_level,
                    from_assignment,
                    ..
                } => {
                    let (remainder_scope, init_scope) = (*remainder_scope, *init_scope);
                    let (initializer, else_block) = (*initializer, *else_block);
                    // The `else` block is built first: it is inside the scope
                    // around this statement, not the `let`'s.
                    let else_range = thir.blocks[else_block].range;
                    let never = self.cx.interner.never();
                    let dummy = self.temp(never, else_range);
                    let failure_entry = self.cfg.start_new_block();
                    let failure_block = self
                        .ast_block(dummy, failure_entry, else_block)
                        .into_block();
                    self.cfg.terminate(
                        failure_block,
                        self.source_info(else_range),
                        TerminatorKind::Unreachable,
                    );
                    self.push_scope(remainder_scope);
                    let_scope_stack.push(remainder_scope);
                    let remainder_range = self.scope_range(remainder_scope);
                    let visibility_scope =
                        Some(self.new_source_scope(remainder_range, LintLevel::Inherited));
                    let initializer_range = thir.exprs[initializer].range;
                    let failure_and_block = self.in_scope(init_scope, *lint_level, |this| {
                        let _ = this.declare_bindings(
                            visibility_scope,
                            remainder_range,
                            pattern,
                            None,
                            Some((Some(&destination), initializer_range)),
                            !from_assignment,
                        );
                        let (matching, failure) =
                            this.in_if_then_scope(last_remainder_scope, |this| {
                                this.lower_let_expr(
                                    block,
                                    initializer,
                                    pattern,
                                    None,
                                    initializer_range,
                                    DeclareLetBindings::No,
                                )
                            });
                        matching.and(failure)
                    });
                    let failure = unpack!(block = failure_and_block);
                    self.cfg.goto(failure, source_info, failure_entry);
                    if let Some(source_scope) = visibility_scope {
                        self.source_scope = source_scope;
                    }
                    last_remainder_scope = remainder_scope;
                }
                Stmt::Let {
                    else_block: Some(_),
                    initializer: None,
                    ..
                } => unreachable!("`let ... else` has an initializer"),
                Stmt::Let {
                    remainder_scope,
                    init_scope,
                    pattern,
                    initializer,
                    else_block: None,
                    lint_level,
                    from_assignment,
                    ..
                } => {
                    let (remainder_scope, init_scope) = (*remainder_scope, *init_scope);
                    // The bindings' scope.
                    self.push_scope(remainder_scope);
                    let_scope_stack.push(remainder_scope);
                    let remainder_range = self.scope_range(remainder_scope);
                    let visibility_scope =
                        Some(self.new_source_scope(remainder_range, LintLevel::Inherited));
                    let debug_info = !from_assignment;
                    match *initializer {
                        Some(init) => {
                            block = self
                                .in_scope(init_scope, *lint_level, |this| {
                                    let initializer_range = this.thir.exprs[init].range;
                                    let _ = this.declare_bindings(
                                        visibility_scope,
                                        remainder_range,
                                        pattern,
                                        None,
                                        Some((None, initializer_range)),
                                        debug_info,
                                    );
                                    this.expr_into_pattern(block, pattern, init)
                                })
                                .into_block();
                        }
                        None => {
                            let _: BlockAnd<()> = self.in_scope(init_scope, *lint_level, |this| {
                                let _ = this.declare_bindings(
                                    visibility_scope,
                                    remainder_range,
                                    pattern,
                                    None,
                                    None,
                                    debug_info,
                                );
                                block.unit()
                            });
                            // The bindings are live, uninitialized.
                            self.visit_primary_bindings(pattern, &mut |this, binding| {
                                this.storage_live_binding(
                                    block,
                                    binding.var,
                                    binding.range,
                                    ForGuard::OutsideGuard,
                                    ScheduleDrops::Yes,
                                );
                                this.schedule_drop_for_binding(binding.var, ForGuard::OutsideGuard);
                            });
                        }
                    }
                    // The variables are visible after the initializer.
                    if let Some(source_scope) = visibility_scope {
                        self.source_scope = source_scope;
                    }
                    last_remainder_scope = remainder_scope;
                }
            }
        }
        let destination_ty = self.place_ty(&destination);
        match data.expr {
            Some(tail) => {
                block = self.expr_into_dest(destination, block, tail).into_block();
            }
            None => {
                // A block without a tail is `()`, unless it diverges (it is
                // then of type `!`, and nothing reaches its end).
                if self.cx.interner.is_unit(destination_ty) {
                    let unit = self.cx.interner.unit();
                    self.cfg
                        .push_assign_unit(block, source_info, destination, unit);
                }
            }
        }
        for scope in let_scope_stack.into_iter().rev() {
            block = self.pop_scope(scope, block).into_block();
        }
        self.source_scope = outer_source_scope;
        block.unit()
    }
}
