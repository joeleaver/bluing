//! The moves in constants promoted out of a body, as rustc checks them
//! (its `MoveVisitor`): promoted constants are right by construction but
//! for moves out of what cannot be moved out of (`&{ [S][0] }`).

use super::MirBorrowckCtxt;
use crate::mir::{
    AssertKind, BasicBlock, Body, Location, Operand, Rvalue, Statement, StatementKind, Terminator,
    TerminatorKind,
};

impl MirBorrowckCtxt<'_, '_> {
    /// Records the moves out of what cannot be moved out of in `promoted`.
    pub(super) fn check_promoted_moves(&mut self, promoted: &Body) {
        for (index, block) in promoted.basic_blocks.iter().enumerate() {
            let block_id = BasicBlock(index as u32);
            for (statement_index, statement) in block.statements.iter().enumerate() {
                let location = Location {
                    block: block_id,
                    statement_index,
                };
                visit_moves_in_statement(self, statement, location);
            }
            let location = promoted.terminator_loc(block_id);
            visit_moves_in_terminator(self, block.terminator(), location);
        }
    }
}

/// Checks the operands moved in a promoted constant's statement (rustc's
/// `MoveVisitor`).
fn visit_moves_in_statement(
    mbcx: &mut MirBorrowckCtxt<'_, '_>,
    statement: &Statement,
    location: Location,
) {
    if let StatementKind::Assign(_, rvalue) = &statement.kind {
        for operand in rvalue_operands(rvalue) {
            if let Operand::Move(place) = operand {
                mbcx.check_movable_place(location, place);
            }
        }
    }
}

fn visit_moves_in_terminator(
    mbcx: &mut MirBorrowckCtxt<'_, '_>,
    terminator: &Terminator,
    location: Location,
) {
    let mut check = |operand: &Operand| {
        if let Operand::Move(place) = operand {
            mbcx.check_movable_place(location, place);
        }
    };
    match &terminator.kind {
        TerminatorKind::SwitchInt { discr, .. } => check(discr),
        TerminatorKind::Call { func, args, .. } => {
            check(func);
            args.iter().for_each(|arg| check(&arg.node));
        }
        TerminatorKind::Assert { cond, msg, .. } => {
            check(cond);
            if let AssertKind::BoundsCheck { len, index } = &**msg {
                check(len);
                check(index);
            }
        }
        _ => {}
    }
}

/// The operands of `rvalue`, in rustc's visiting order.
fn rvalue_operands(rvalue: &Rvalue) -> Vec<&Operand> {
    match rvalue {
        Rvalue::Use(operand, _)
        | Rvalue::Repeat(operand, _)
        | Rvalue::UnaryOp(_, operand)
        | Rvalue::Cast(_, operand, _) => vec![operand],
        Rvalue::BinaryOp(_, operands) => vec![&operands.0, &operands.1],
        Rvalue::Aggregate(_, operands) => operands.iter().collect(),
        Rvalue::Ref(..)
        | Rvalue::RawPtr(..)
        | Rvalue::Discriminant(_)
        | Rvalue::CopyForDeref(_) => Vec::new(),
    }
}
