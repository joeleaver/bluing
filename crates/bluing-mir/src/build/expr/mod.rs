//! Building expressions, in rustc's four ways: as a place (`as_place`), as
//! an operand (`as_operand`, which may make a temporary, `as_temp`), as an
//! rvalue (`as_rvalue`), or into a destination place (`into`). Each
//! expression has a category saying which way suits it; the others go
//! through it.

mod as_constant;
mod as_operand;
mod as_place;
mod as_rvalue;
mod as_temp;
mod into;
mod stmt;

use crate::thir::ExprKind;

pub(super) use as_place::len_of_slice_or_array;

/// Which way of building an expression suits it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Category {
    /// A place: a local, or a projection of one.
    Place,
    /// A constant.
    Constant,
    /// A value built by an rvalue, or into a destination.
    Rvalue(RvalueFunc),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RvalueFunc {
    /// Best built into a destination ([`super::Builder::expr_into_dest`]).
    Into,
    /// Best built as an rvalue ([`super::Builder::as_rvalue`]).
    AsRvalue,
}

impl Category {
    /// The category of an expression; `None` for a scope, whose value
    /// decides.
    pub(super) fn of(kind: &ExprKind) -> Option<Category> {
        Some(match kind {
            ExprKind::Scope { .. } => return None,
            ExprKind::Field { .. }
            | ExprKind::Deref { .. }
            | ExprKind::Index { .. }
            | ExprKind::VarRef { .. } => Category::Place,
            ExprKind::LogicalOp { .. }
            | ExprKind::Match { .. }
            | ExprKind::If { .. }
            | ExprKind::Let { .. }
            | ExprKind::NeverToAny { .. }
            | ExprKind::Use { .. }
            | ExprKind::Adt(_)
            | ExprKind::Borrow { .. }
            | ExprKind::RawBorrow { .. }
            | ExprKind::Call { .. }
            | ExprKind::Loop { .. }
            | ExprKind::Block { .. }
            | ExprKind::Break { .. }
            | ExprKind::Continue { .. }
            | ExprKind::Return { .. } => Category::Rvalue(RvalueFunc::Into),
            ExprKind::Array { .. }
            | ExprKind::Tuple { .. }
            | ExprKind::Unary { .. }
            | ExprKind::Binary { .. }
            | ExprKind::Compare { .. }
            | ExprKind::Cast { .. }
            | ExprKind::PointerCoercion { .. }
            | ExprKind::Repeat { .. }
            | ExprKind::Assign { .. }
            | ExprKind::AssignOp { .. } => Category::Rvalue(RvalueFunc::AsRvalue),
            ExprKind::Literal { .. }
            | ExprKind::NonHirLiteral { .. }
            | ExprKind::ZstLiteral
            | ExprKind::ConstParam { .. }
            | ExprKind::StaticRef { .. }
            | ExprKind::NamedConst { .. } => Category::Constant,
        })
    }
}
