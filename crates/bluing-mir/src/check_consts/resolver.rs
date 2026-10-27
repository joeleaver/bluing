//! The qualifs of locals through a body, as rustc's
//! `check_consts/resolver.rs` finds them: a forward dataflow analysis in
//! which a local gets a qualif when a value with it is assigned to it (or
//! to a part of it), or when it is borrowed in a way that could write to
//! it, and loses it when it dies (or, for `NeedsDrop`, is moved out of
//! while not borrowed). Assigning a value without it does not take it
//! away, as in rustc.

use std::collections::VecDeque;
use std::marker::PhantomData;

use super::qualifs::{self, HasMutInterior, NeedsDrop, Qualif};
use super::{ConstCx, ConstQualifs};
use crate::mir::visit::{PlaceContext, Visitor};
use crate::mir::{
    BasicBlock, BorrowKind, Local, Location, Operand, Place, Rvalue, Statement, StatementKind,
    Terminator, TerminatorKind,
};

/// The qualifs of what the body returns: of `_0` at the first `return`,
/// or of any value of the return type if the body never returns.
pub fn qualifs_in_return_place(ccx: &mut ConstCx<'_, '_, '_>) -> ConstQualifs {
    let return_block = ccx
        .body
        .basic_blocks
        .iter()
        .position(|block| matches!(block.terminator().kind, TerminatorKind::Return));
    let ret_ty = ccx.body.return_ty();
    let Some(return_block) = return_block else {
        return ConstQualifs {
            has_mut_interior: HasMutInterior::in_any_value_of_ty(ccx, ret_ty),
            needs_drop: NeedsDrop::in_any_value_of_ty(ccx, ret_ty),
        };
    };
    let block = BasicBlock(return_block as u32);
    ConstQualifs {
        needs_drop: in_return_place::<NeedsDrop>(ccx, block),
        has_mut_interior: in_return_place::<HasMutInterior>(ccx, block),
    }
}

/// Whether `_0` has qualif `Q` before `block`'s terminator.
fn in_return_place<Q: Qualif>(ccx: &mut ConstCx<'_, '_, '_>, block: BasicBlock) -> bool {
    let ret_ty = ccx.body.return_ty();
    if !Q::in_any_value_of_ty(ccx, ret_ty) {
        return false;
    }
    let mut state = analyze::<Q>(ccx).swap_remove(block.index());
    let body = ccx.body;
    let data = body.block(block);
    for (index, statement) in data.statements.iter().enumerate() {
        let location = Location {
            block,
            statement_index: index,
        };
        Transfer::<Q>::new(ccx, &mut state).visit_statement(statement, location);
    }
    state.qualif[0]
}

/// Which locals have the qualif, and which were borrowed (and so may
/// have it written into them).
#[derive(Clone, Debug, PartialEq, Eq)]
struct State {
    qualif: Vec<bool>,
    borrow: Vec<bool>,
}

impl State {
    /// Adds what `other` has; whether anything changed. As in rustc, the
    /// borrowed locals are only joined when the qualified ones did not
    /// change.
    fn join(&mut self, other: &State) -> bool {
        join(&mut self.qualif, &other.qualif) || join(&mut self.borrow, &other.borrow)
    }
}

fn join(set: &mut [bool], other: &[bool]) -> bool {
    let mut changed = false;
    for (old, &new) in set.iter_mut().zip(other) {
        if new && !*old {
            *old = true;
            changed = true;
        }
    }
    changed
}

/// The state on entry to each block, as rustc's dataflow engine finds it:
/// every block starts with nothing but the start block, they are visited
/// in reverse postorder, and then again while what flows into them
/// changes.
fn analyze<Q: Qualif>(ccx: &mut ConstCx<'_, '_, '_>) -> Vec<State> {
    let body = ccx.body;
    let count = body.local_decls.len();
    let bottom = State {
        qualif: vec![false; count],
        borrow: vec![false; count],
    };
    let mut entry = vec![bottom; body.basic_blocks.len()];
    for arg in 1..=body.arg_count {
        let ty = body.local_decls[arg].ty;
        entry[0].qualif[arg] = Q::in_any_value_of_ty(ccx, ty);
    }
    let mut worklist: VecDeque<BasicBlock> = body.reverse_postorder().into();
    let mut queued = vec![false; body.basic_blocks.len()];
    for block in &worklist {
        queued[block.index()] = true;
    }
    while let Some(block) = worklist.pop_front() {
        queued[block.index()] = false;
        let mut state = entry[block.index()].clone();
        let data = body.block(block);
        Transfer::<Q>::new(ccx, &mut state).visit_basic_block(block, data);
        let mut propagate = |target: BasicBlock, state: &State| {
            if entry[target.index()].join(state) && !queued[target.index()] {
                queued[target.index()] = true;
                worklist.push_back(target);
            }
        };
        let kind = &data.terminator().kind;
        // A call's result is assigned only on the edge where it returns.
        if let TerminatorKind::Call {
            destination,
            target: Some(target),
            ..
        } = kind
        {
            let mut returned = state.clone();
            Transfer::<Q>::new(ccx, &mut returned).call_return_effect(destination);
            propagate(*target, &returned);
            for succ in kind.successors().into_iter().skip(1) {
                propagate(succ, &state);
            }
        } else {
            for succ in kind.successors() {
                propagate(succ, &state);
            }
        }
    }
    entry
}

/// What a statement or terminator does to the state.
struct Transfer<'t, 'c, 'a, 'cx, Q> {
    ccx: &'t mut ConstCx<'c, 'a, 'cx>,
    state: &'t mut State,
    _qualif: PhantomData<Q>,
}

impl<'t, 'c, 'a, 'cx, Q: Qualif> Transfer<'t, 'c, 'a, 'cx, Q> {
    fn new(ccx: &'t mut ConstCx<'c, 'a, 'cx>, state: &'t mut State) -> Self {
        Transfer {
            ccx,
            state,
            _qualif: PhantomData,
        }
    }

    fn assign_qualif_direct(&mut self, place: &Place, value: bool) {
        // A value without the qualif keeps the place's, as in rustc (Bluing
        // has no unions, whose fields would always give it).
        if value {
            self.state.qualif[place.local.index()] = true;
        }
    }

    fn call_return_effect(&mut self, destination: &Place) {
        let ccx = &mut *self.ccx;
        let ty = destination
            .ty(&ccx.body.local_decls, &mut ccx.cx.interner)
            .ty;
        let qualif = Q::in_any_value_of_ty(ccx, ty);
        if !destination.is_indirect() {
            self.assign_qualif_direct(destination, qualif);
        }
    }

    /// Borrowing `place` in a way that may write to it qualifies it, if
    /// its type may have the qualif.
    fn borrowed(&mut self, place: &Place) {
        let ccx = &mut *self.ccx;
        let ty = place.ty(&ccx.body.local_decls, &mut ccx.cx.interner).ty;
        if Q::in_any_value_of_ty(ccx, ty) {
            self.state.qualif[place.local.index()] = true;
            self.state.borrow[place.local.index()] = true;
        }
    }
}

impl<Q: Qualif> Visitor for Transfer<'_, '_, '_, '_, Q> {
    fn visit_operand(&mut self, operand: &Operand, location: Location) {
        self.super_operand(operand, location);
        if Q::IS_CLEARED_ON_MOVE
            && let Operand::Move(place) = operand
            && let Some(local) = place.as_local()
            && !self.state.borrow[local.index()]
        {
            self.state.qualif[local.index()] = false;
        }
    }

    fn visit_assign(&mut self, place: &Place, rvalue: &Rvalue, location: Location) {
        let qualif = {
            let state = &*self.state;
            let mut in_local =
                |_: &mut ConstCx<'_, '_, '_>, local: Local| state.qualif[local.index()];
            qualifs::in_rvalue::<Q>(self.ccx, &mut in_local, rvalue)
        };
        if !place.is_indirect() {
            self.assign_qualif_direct(place, qualif);
        }
        // After the place's qualif: a move out of it may clear it.
        self.super_assign(place, rvalue, location);
    }

    fn visit_rvalue(&mut self, rvalue: &Rvalue, location: Location) {
        self.super_rvalue(rvalue, location);
        match rvalue {
            // Raw pointers may always write.
            Rvalue::RawPtr(_, place) if !place.is_indirect() => self.borrowed(place),
            Rvalue::Ref(kind, place) if !place.is_indirect() => {
                let may_write = match kind {
                    BorrowKind::Mut { .. } => true,
                    BorrowKind::Shared | BorrowKind::Fake(_) => {
                        let ccx = &mut *self.ccx;
                        let ty = place.ty(&ccx.body.local_decls, &mut ccx.cx.interner).ty;
                        !ccx.env.is_freeze(ccx.cx, ty)
                    }
                };
                if may_write {
                    self.borrowed(place);
                }
            }
            _ => {}
        }
    }

    fn visit_statement(&mut self, statement: &Statement, location: Location) {
        match statement.kind {
            StatementKind::StorageDead(local) => {
                self.state.qualif[local.index()] = false;
                self.state.borrow[local.index()] = false;
            }
            _ => self.super_statement(statement, location),
        }
    }

    // The call's result is the edge's effect (`call_return_effect`).
    fn visit_terminator(&mut self, terminator: &Terminator, location: Location) {
        self.super_terminator(terminator, location);
    }

    fn visit_local(&mut self, _: Local, _: PlaceContext, _: Location) {}
}
