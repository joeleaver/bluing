//! The small passes rustc runs on MIR after borrow checking:
//! `CleanupPostBorrowck` (what only borrow checking needed goes),
//! `AddCallGuards::CriticalCallEdges` (a call that may unwind does not
//! return straight to a block other edges reach), and
//! `AbortUnwindingCalls` (on wasm32 with `panic=abort` nothing unwinds).

use crate::mir::Body;
use crate::mir::{
    BasicBlock, BasicBlockData, BorrowKind, CastKind, PointerCoercion, Rvalue, StatementKind,
    Terminator, TerminatorKind, UnwindAction,
};
use crate::transform::simplify::remove_dead_blocks;

/// Fake reads and fake borrows become `nop`s, false edges plain gotos, and
/// the pointer coercions borrow checking told apart from casts become
/// `PtrToPtr` casts.
pub fn cleanup_post_borrowck(body: &mut Body) {
    for block in &mut body.basic_blocks {
        for statement in &mut block.statements {
            match &mut statement.kind {
                StatementKind::FakeRead(..)
                | StatementKind::Assign(_, Rvalue::Ref(BorrowKind::Fake(_), _)) => {
                    statement.kind = StatementKind::Nop;
                }
                StatementKind::Assign(_, Rvalue::Cast(kind, ..))
                    if matches!(
                        kind,
                        CastKind::PointerCoercion(
                            PointerCoercion::ArrayToPointer | PointerCoercion::MutToConstPointer,
                            _
                        )
                    ) =>
                {
                    *kind = CastKind::PtrToPtr;
                }
                _ => {}
            }
        }
        let terminator = block
            .terminator
            .as_mut()
            .expect("every block is terminated");
        if let TerminatorKind::FalseEdge { real_target, .. }
        | TerminatorKind::FalseUnwind { real_target, .. } = terminator.kind
        {
            terminator.kind = TerminatorKind::Goto {
                target: real_target,
            };
        }
    }
}

/// Splits each edge from a call that may unwind to a block other edges
/// reach, with a block that only goes there.
pub fn critical_call_edges(body: &mut Body) {
    let mut pred_count = vec![0u8; body.basic_blocks.len()];
    for block in &body.basic_blocks {
        for succ in block.terminator().kind.successors() {
            pred_count[succ.index()] = pred_count[succ.index()].saturating_add(1);
        }
    }
    let mut work = Vec::new();
    for (index, block) in body.basic_blocks.iter().enumerate() {
        if let TerminatorKind::Call {
            target: Some(target),
            unwind: UnwindAction::Cleanup(_) | UnwindAction::Terminate,
            ..
        } = block.terminator().kind
            && pred_count[target.index()] > 1
        {
            work.push(index);
        }
    }
    let mut new_blocks = Vec::new();
    let count = body.basic_blocks.len();
    for index in work {
        let block = &mut body.basic_blocks[index];
        let is_cleanup = block.is_cleanup;
        let terminator = block
            .terminator
            .as_mut()
            .expect("every block is terminated");
        let source_info = terminator.source_info;
        let TerminatorKind::Call {
            target: Some(target),
            ..
        } = &mut terminator.kind
        else {
            unreachable!("a call that returns");
        };
        new_blocks.push(BasicBlockData {
            statements: Vec::new(),
            terminator: Some(Terminator {
                source_info,
                kind: TerminatorKind::Goto { target: *target },
            }),
            is_cleanup,
        });
        *target = BasicBlock((count + new_blocks.len() - 1) as u32);
    }
    body.basic_blocks.extend(new_blocks);
}

/// In a function (not a constant or static), every terminator that could
/// unwind cannot, and `resume` cannot be reached: wasm32 without the
/// exception handling feature, under `panic=abort`, does not unwind. The
/// cleanup blocks nothing reaches then go.
pub fn abort_unwinding_calls(body: &mut Body) {
    if !matches!(
        body.owner,
        crate::mir::MirOwner::Body(bluing_hir::body::BodyOwner::Fn(_))
    ) {
        return;
    }
    for block in &mut body.basic_blocks {
        let is_cleanup = block.is_cleanup;
        let terminator = block
            .terminator
            .as_mut()
            .expect("every block is terminated");
        if let TerminatorKind::UnwindResume = terminator.kind {
            terminator.kind = TerminatorKind::Unreachable;
        }
        if is_cleanup {
            continue;
        }
        match &mut terminator.kind {
            TerminatorKind::Call { unwind, .. }
            | TerminatorKind::Drop { unwind, .. }
            | TerminatorKind::Assert { unwind, .. }
            | TerminatorKind::FalseUnwind { unwind, .. } => *unwind = UnwindAction::Unreachable,
            _ => {}
        }
    }
    remove_dead_blocks(body);
}
