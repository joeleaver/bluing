//! Expressions into new temporaries.

use bluing_ty::ty::{Mutability, TyKind};

use crate::build::scope::DropKind;
use crate::build::{BlockAnd, BlockAndExt, Builder};
use crate::mir::{BasicBlock, Local, LocalDecl, LocalInfo, Place, SourceInfo, StatementKind};
use crate::scope::Scope;
use crate::thir::{Block, ExprId, ExprKind};

impl Builder<'_, '_> {
    /// Builds `expr` into a new temporary that lives in `temp_lifetime`
    /// (`None`: to the end of the program, in a constant) and is dropped
    /// there.
    pub(in crate::build) fn as_temp(
        &mut self,
        mut block: BasicBlock,
        temp_lifetime: Option<Scope>,
        expr_id: ExprId,
        mutability: Mutability,
    ) -> BlockAnd<Local> {
        let expr = &self.thir.exprs[expr_id];
        if let ExprKind::Scope {
            scope,
            value,
            lint_level,
        } = expr.kind
        {
            return self.in_scope(scope, lint_level, |this| {
                this.as_temp(block, temp_lifetime, value, mutability)
            });
        }
        let (ty, range) = (expr.ty, expr.range);
        // A guard built for each alternative of an or-pattern makes its
        // temporaries once.
        let deduplicate =
            self.fixed_temps_scope.is_some() && self.fixed_temps_scope == temp_lifetime;
        let temp = match self.fixed_temps.get(&expr_id) {
            Some(&temp) if deduplicate => temp,
            _ => {
                let info = match expr.kind {
                    ExprKind::StaticRef { id } => LocalInfo::StaticRef(id),
                    _ => LocalInfo::Temp,
                };
                self.push_local(LocalDecl {
                    mutability,
                    ty,
                    source_info: SourceInfo::outermost(range),
                    info,
                })
            }
        };
        if deduplicate {
            self.fixed_temps.insert(expr_id, temp);
        }
        let diverges_without_value = match &expr.kind {
            ExprKind::Break { .. } | ExprKind::Continue { .. } | ExprKind::Return { .. } => true,
            ExprKind::Block { block } => {
                let Block {
                    expr: tail,
                    targeted_by_break,
                    ..
                } = &self.thir.blocks[*block];
                tail.is_none()
                    && !targeted_by_break
                    && matches!(self.cx.interner.kind(ty), TyKind::Never)
            }
            _ => false,
        };
        if !diverges_without_value {
            self.cfg.push(
                block,
                self.source_info(range),
                StatementKind::StorageLive(temp),
            );
            if let Some(lifetime) = temp_lifetime {
                self.schedule_drop(lifetime, temp, DropKind::Storage);
            }
        }
        block = self
            .expr_into_dest(Place::local(temp), block, expr_id)
            .into_block();
        if let Some(lifetime) = temp_lifetime {
            self.schedule_drop(lifetime, temp, DropKind::Value);
        }
        block.and(temp)
    }
}
