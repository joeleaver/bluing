//! Walking THIR, as rustc's `rustc_middle::thir::visit`: each `walk_*`
//! visits the parts of a node in order, and a visitor overrides the
//! `visit_*` methods of the nodes it looks at.

use super::{Arm, Block, Expr, ExprKind, Pat, Stmt, Thir};

pub trait Visitor<'t> {
    fn thir(&self) -> &'t Thir;

    fn visit_expr(&mut self, expr: &'t Expr) {
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &'t Stmt) {
        walk_stmt(self, stmt);
    }

    fn visit_block(&mut self, block: &'t Block) {
        walk_block(self, block);
    }

    fn visit_arm(&mut self, arm: &'t Arm) {
        walk_arm(self, arm);
    }

    fn visit_pat(&mut self, _pat: &'t Pat) {}
}

pub fn walk_expr<'t, V: Visitor<'t> + ?Sized>(visitor: &mut V, expr: &'t Expr) {
    let thir = visitor.thir();
    let visit = |visitor: &mut V, id| visitor.visit_expr(&thir.exprs[id]);
    match &expr.kind {
        ExprKind::Scope { value, .. } => visit(visitor, *value),
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
            ..
        } => {
            visit(visitor, *condition);
            visit(visitor, *then_branch);
            if let Some(else_branch) = else_branch {
                visit(visitor, *else_branch);
            }
        }
        ExprKind::Call { fun, args, .. } => {
            visit(visitor, *fun);
            for &arg in args {
                visit(visitor, arg);
            }
        }
        ExprKind::Deref { arg }
        | ExprKind::Unary { arg, .. }
        | ExprKind::Borrow { arg, .. }
        | ExprKind::RawBorrow { arg, .. } => visit(visitor, *arg),
        ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Compare { lhs, rhs, .. }
        | ExprKind::LogicalOp { lhs, rhs, .. }
        | ExprKind::Assign { lhs, rhs }
        | ExprKind::AssignOp { lhs, rhs, .. }
        | ExprKind::Index {
            lhs, index: rhs, ..
        } => {
            visit(visitor, *lhs);
            visit(visitor, *rhs);
        }
        ExprKind::Cast { source }
        | ExprKind::Use { source }
        | ExprKind::NeverToAny { source }
        | ExprKind::PointerCoercion { source, .. } => visit(visitor, *source),
        ExprKind::Loop { body } => visit(visitor, *body),
        ExprKind::Let { expr, pat } => {
            visit(visitor, *expr);
            visitor.visit_pat(pat);
        }
        ExprKind::Match { scrutinee, arms } => {
            visit(visitor, *scrutinee);
            for &arm in arms {
                visitor.visit_arm(&thir.arms[arm]);
            }
        }
        ExprKind::Block { block } => visitor.visit_block(&thir.blocks[*block]),
        ExprKind::Field { lhs, .. } => visit(visitor, *lhs),
        ExprKind::Break { value, .. } | ExprKind::Return { value } => {
            if let Some(value) = value {
                visit(visitor, *value);
            }
        }
        ExprKind::Repeat { value, .. } => visit(visitor, *value),
        ExprKind::Array { fields } | ExprKind::Tuple { fields } => {
            for &field in fields {
                visit(visitor, field);
            }
        }
        ExprKind::Adt(adt) => {
            for field in &adt.fields {
                visit(visitor, field.expr);
            }
            if let Some(base) = &adt.base {
                visit(visitor, base.base);
            }
        }
        ExprKind::VarRef { .. }
        | ExprKind::Continue { .. }
        | ExprKind::Literal { .. }
        | ExprKind::NonHirLiteral { .. }
        | ExprKind::ZstLiteral
        | ExprKind::NamedConst { .. }
        | ExprKind::ConstParam { .. }
        | ExprKind::StaticRef { .. } => {}
    }
}

pub fn walk_stmt<'t, V: Visitor<'t> + ?Sized>(visitor: &mut V, stmt: &'t Stmt) {
    let thir = visitor.thir();
    match stmt {
        Stmt::Expr { expr, .. } => visitor.visit_expr(&thir.exprs[*expr]),
        Stmt::Let {
            pattern,
            initializer,
            else_block,
            ..
        } => {
            if let Some(initializer) = initializer {
                visitor.visit_expr(&thir.exprs[*initializer]);
            }
            visitor.visit_pat(pattern);
            if let Some(block) = else_block {
                visitor.visit_block(&thir.blocks[*block]);
            }
        }
    }
}

pub fn walk_block<'t, V: Visitor<'t> + ?Sized>(visitor: &mut V, block: &'t Block) {
    let thir = visitor.thir();
    for &stmt in &block.stmts {
        visitor.visit_stmt(&thir.stmts[stmt]);
    }
    if let Some(expr) = block.expr {
        visitor.visit_expr(&thir.exprs[expr]);
    }
}

pub fn walk_arm<'t, V: Visitor<'t> + ?Sized>(visitor: &mut V, arm: &'t Arm) {
    let thir = visitor.thir();
    if let Some(guard) = arm.guard {
        visitor.visit_expr(&thir.exprs[guard]);
    }
    visitor.visit_pat(&arm.pattern);
    visitor.visit_expr(&thir.exprs[arm.body]);
}
