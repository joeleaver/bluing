//! In a constant or (immutable) static, a mutable borrow of a temporary whose
//! lifetime was extended to the end of the program (E0764), which would
//! leave mutable memory in its final value. A place may escape when it is
//! a local maybe still live where the body returns (rustc's
//! `MaybeStorageLive`); a borrow through a reference, or in a `const fn`,
//! is of memory that does not.

use bluing_base::{Code, Diagnostic};
use bluing_hir::body::BodyOwner;
use bluing_ty::TyCx;

use crate::mir::{Body, BorrowKind, RawPtrKind, Rvalue, StatementKind, TerminatorKind};

/// The E0764 errors of `body`.
pub fn check_escaping_mut_borrows(cx: &TyCx<'_>, body: &Body) -> Vec<Diagnostic> {
    let hir = cx.hir;
    let file = match body.owner.body() {
        BodyOwner::Const(id) => hir.consts[id].loc.file,
        BodyOwner::AnonConst(id) => cx.anon_consts[id].file,
        BodyOwner::Static(id) if !hir.statics[id].is_mut => hir.statics[id].loc.file,
        // A mutable static may hold mutable references (`&mut [1, 2]`),
        // and a `const fn`'s locals do not outlive it.
        BodyOwner::Static(_) | BodyOwner::Fn(_) => return Vec::new(),
    };
    let escaping = locals_live_at_return(body);
    let mut diagnostics = Vec::new();
    for block in &body.basic_blocks {
        for statement in &block.statements {
            let StatementKind::Assign(_, rvalue) = &statement.kind else {
                continue;
            };
            let (Rvalue::Ref(BorrowKind::Mut { .. }, place)
            | Rvalue::RawPtr(RawPtrKind::Mut, place)) = rvalue
            else {
                continue;
            };
            if !place.is_indirect() && escaping[place.local.index()] {
                diagnostics.push(Diagnostic::new(
                    file,
                    statement.source_info.range,
                    Code::NonConst,
                    "mutable borrows of temporaries that have their lifetime extended until the \
                     end of the program are not allowed",
                ));
            }
        }
    }
    diagnostics
}

/// Whether each local may be live at a reachable `Return`.
fn locals_live_at_return(body: &Body) -> Vec<bool> {
    let count = body.local_decls.len();
    let mut entry = body.always_storage_live_locals();
    // The arguments are live on entry.
    for live in &mut entry[1..=body.arg_count] {
        *live = true;
    }
    let mut states: Vec<Option<Vec<bool>>> = vec![None; body.basic_blocks.len()];
    states[0] = Some(entry);
    let mut worklist = vec![0];
    let mut at_return = vec![false; count];
    while let Some(index) = worklist.pop() {
        let mut live = states[index]
            .clone()
            .expect("a block on the worklist has a state");
        let block = &body.basic_blocks[index];
        for statement in &block.statements {
            match statement.kind {
                StatementKind::StorageLive(local) => live[local.index()] = true,
                StatementKind::StorageDead(local) => live[local.index()] = false,
                _ => {}
            }
        }
        let terminator = &block.terminator().kind;
        if let TerminatorKind::Return = terminator {
            for (escapes, &live) in at_return.iter_mut().zip(&live) {
                *escapes |= live;
            }
        }
        for succ in terminator.successors() {
            let state = &mut states[succ.index()];
            let changed = match state {
                None => {
                    *state = Some(live.clone());
                    true
                }
                Some(state) => {
                    let mut changed = false;
                    for (old, &new) in state.iter_mut().zip(&live) {
                        if new && !*old {
                            *old = true;
                            changed = true;
                        }
                    }
                    changed
                }
            };
            if changed {
                worklist.push(succ.index());
            }
        }
    }
    at_return
}
