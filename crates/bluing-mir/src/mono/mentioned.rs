//! What a body mentions, and which of its blocks run once its generic
//! parameters are known: rustc's `MentionedItems` pass and
//! `traversal::mono_reachable`. The collector evaluates the constants of
//! every item mentioned, even in code optimizations would remove, so that
//! whether a constant's failure is reported does not depend on them.

use bluing_ty::ty::{Substs, Ty};

use crate::interpret::Evaluator;
use crate::mir::visit::Visitor;
use crate::mir::{
    BasicBlock, Body, CastKind, ConstantValue, Location, Operand, PointerCoercion, Rvalue,
    StatementKind, Terminator, TerminatorKind,
};

/// Something a body mentions, before monomorphization (rustc's
/// `MentionedItem`). Unsizing casts, which rustc mentions for the vtables
/// they may need, are left out: Bluing has no trait objects yet
/// (milestone 7).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MentionedItem {
    /// A function called or made into a function pointer, by its type.
    Fn(Ty),
    /// A type dropped.
    Drop(Ty),
}

/// Everything `body` mentions, with where (rustc's `MentionedItems` pass,
/// on the body before optimizations: Bluing does not optimize).
pub fn mentioned_items(ev: &mut Evaluator<'_, '_>, body: &Body) -> Vec<(MentionedItem, Location)> {
    struct Mentioned<'a, 'e, 'cx> {
        ev: &'a mut Evaluator<'e, 'cx>,
        body: &'a Body,
        items: Vec<(MentionedItem, Location)>,
    }
    impl Visitor for Mentioned<'_, '_, '_> {
        fn visit_terminator(&mut self, terminator: &Terminator, location: Location) {
            self.super_terminator(terminator, location);
            match &terminator.kind {
                TerminatorKind::Call { func, .. } => {
                    let ty = func.ty(&self.body.local_decls, &mut self.ev.cx.interner);
                    self.items.push((MentionedItem::Fn(ty), location));
                }
                TerminatorKind::Drop { place, .. } => {
                    let ty = place
                        .ty(&self.body.local_decls, &mut self.ev.cx.interner)
                        .ty;
                    self.items.push((MentionedItem::Drop(ty), location));
                }
                _ => {}
            }
        }

        fn visit_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
            self.super_rvalue(rvalue, location);
            if let Rvalue::Cast(
                CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _),
                operand,
                _,
            ) = rvalue
            {
                let ty = operand.ty(&self.body.local_decls, &mut self.ev.cx.interner);
                self.items.push((MentionedItem::Fn(ty), location));
            }
        }
    }
    let mut visitor = Mentioned {
        ev,
        body,
        items: Vec::new(),
    };
    for (index, block) in body.basic_blocks.iter().enumerate() {
        visitor.visit_basic_block(BasicBlock(index as u32), block);
    }
    visitor.items
}

/// The blocks of `body` that can run for `substs`: from the start,
/// following only the target of a `switchInt` on a constant, or on a
/// local the block's last statement (but storage markers) assigns a
/// constant to (`if false`), as rustc's `mono_reachable`.
pub fn mono_reachable(ev: &mut Evaluator<'_, '_>, body: &Body, substs: Substs) -> Vec<BasicBlock> {
    let mut visited = vec![false; body.basic_blocks.len()];
    // rustc keeps its worklist as a set and takes the smallest block.
    let mut worklist = std::collections::BTreeSet::from([BasicBlock(0)]);
    let mut order = Vec::new();
    while let Some(block) = worklist.pop_first() {
        if std::mem::replace(&mut visited[block.index()], true) {
            continue;
        }
        order.push(block);
        let data = body.block(block);
        let successors = match const_switch(ev, body, block, substs) {
            Some(target) => vec![target],
            None => data.terminator().kind.successors(),
        };
        for successor in successors {
            if !visited[successor.index()] {
                worklist.insert(successor);
            }
        }
    }
    order
}

/// The target of `block`'s `switchInt` if what it switches on is a
/// constant once monomorphized (rustc's `try_const_mono_switchint`).
pub fn const_switch(
    ev: &mut Evaluator<'_, '_>,
    body: &Body,
    block: BasicBlock,
    substs: Substs,
) -> Option<BasicBlock> {
    let data = body.block(block);
    let TerminatorKind::SwitchInt { discr, targets } = &data.terminator().kind else {
        return None;
    };
    let constant = match discr {
        Operand::Constant(constant) => constant,
        Operand::Copy(place) | Operand::Move(place) => {
            let last = data.statements.iter().rev().find(|statement| {
                !matches!(
                    statement.kind,
                    StatementKind::StorageLive(_) | StatementKind::StorageDead(_)
                )
            })?;
            let StatementKind::Assign(assigned, Rvalue::Use(Operand::Constant(constant), _)) =
                &last.kind
            else {
                return None;
            };
            if assigned != place {
                return None;
            }
            constant
        }
    };
    let bits = eval_bits(ev, &constant.value, substs)?;
    let target = (targets.values.iter())
        .find(|(value, _)| *value == bits)
        .map_or(targets.otherwise, |(_, target)| *target);
    Some(target)
}

/// The bits of a scalar constant once monomorphized, if they are known
/// (rustc's `try_eval_bits`).
fn eval_bits(ev: &mut Evaluator<'_, '_>, value: &ConstantValue, substs: Substs) -> Option<u128> {
    use bluing_ty::ty::{Const, GenericArg};
    match *value {
        ConstantValue::Scalar(bits) => Some(bits),
        ConstantValue::Ty(Const::Value(bits)) => Some(bits),
        ConstantValue::Ty(Const::Param(index)) => {
            match ev.cx.interner.args(substs)[index.0 as usize] {
                GenericArg::Const(Const::Value(bits)) => Some(bits),
                _ => None,
            }
        }
        ConstantValue::Unevaluated { def, substs: args } => {
            let args = super::instance::monomorphize_substs(ev, args, substs);
            let value = match def {
                crate::mir::ConstDef::Item(id) => ev.eval_const(id, args).ok()?,
                crate::mir::ConstDef::Anon(id) => return ev.eval_anon_bits(id).ok(),
            };
            ev.q.eval.globals.read_scalar_bits(value.alloc)
        }
        _ => None,
    }
}
