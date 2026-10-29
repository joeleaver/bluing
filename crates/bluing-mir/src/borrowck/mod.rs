//! Borrow checking, as rustc's `rustc_borrowck` (see "Milestone 5" in
//! DESIGN.md): the body after promotion is visited in reverse postorder
//! with the dataflow states at each point, and each access to a place is
//! checked: that what it reads was initialized and not moved out of, that
//! what it moves out of can be, and that what it writes is mutable.
//! Regions, borrows and their conflicts come in parts 2 and 3 of the
//! milestone.

mod diagnostics;
mod flow;
mod move_errors;
mod moves;
mod mutability;
mod prefixes;
mod promoted;
mod report;
mod used_muts;

use std::collections::BTreeSet;

use rustc_hash::FxHashSet;

use bluing_base::{Diagnostic, FileId, TextRange};
use bluing_ty::TyCx;
use bluing_typeck::BodyEnv;

use self::diagnostics::DiagnosticsBuffer;
use self::flow::{Borrowck, BorrowckDomain, flow_results};
use crate::dataflow::move_paths::MoveData;
use crate::dataflow::{ResultsVisitor, visit_results};
use crate::mir::{
    AssertKind, Body, BodyGraph, BorrowKind, FakeBorrowKind, Local, LocalInfo, Location,
    MutBorrowKind, Operand, Place, RawPtrKind, Rvalue, Statement, StatementKind, Terminator,
    TerminatorKind,
};
use crate::transform::PromotedMir;

/// Borrow checks `mir` (a body owner's after promotion, in `env`, its
/// source in `file`); the errors found, and the `unused_mut` lint.
pub fn mir_borrowck(
    cx: &mut TyCx<'_>,
    env: &BodyEnv,
    file: FileId,
    mir: &PromotedMir,
) -> Vec<Diagnostic> {
    let mut errors = Vec::new();
    // Promoted constants are right by construction but for moves out of
    // what cannot be moved out of: `&{ [S][0] }`.
    for promoted in &mir.promoted {
        let move_data = MoveData::gather_moves(cx, promoted, &mut |_, _| true);
        let mut mbcx = MirBorrowckCtxt::new(cx, env, file, promoted, &move_data);
        mbcx.check_promoted_moves(promoted);
        mbcx.report_move_errors();
        errors.extend(mbcx.emit_errors());
    }
    let body = &mir.body;
    let move_data = MoveData::gather_moves(cx, body, &mut |_, _| true);
    let mut results = flow_results(body, &move_data);
    let mut mbcx = MirBorrowckCtxt::new(cx, env, file, body, &move_data);
    visit_results(body, body.reverse_postorder(), &mut results, &mut mbcx);
    mbcx.report_move_errors();
    // A temporary that a `mut` variable was moved into and that is
    // mutated makes the `mut` used; a `mut` variable never initialized is
    // left to the unused variable lints.
    let temporary_used_locals: BTreeSet<Local> = (mbcx.used_mut.iter().copied())
        .filter(|&local| !matches!(body.local(local).info, LocalInfo::User { .. }))
        .collect();
    let unused_mut_locals = (mut_vars_iter(body))
        .filter(|local| !mbcx.used_mut.contains(local))
        .collect();
    mbcx.gather_used_muts(temporary_used_locals, unused_mut_locals);
    mbcx.lint_unused_mut();
    errors.extend(mbcx.emit_errors());
    errors
}

/// The `mut` user variables that are not arguments.
fn mut_vars_iter(body: &Body) -> impl Iterator<Item = Local> + '_ {
    (body.arg_count + 1..body.local_decls.len())
        .map(|index| Local(index as u32))
        .filter(|&local| {
            let decl = body.local(local);
            matches!(decl.info, LocalInfo::User { .. })
                && decl.mutability == bluing_ty::ty::Mutability::Mut
        })
}

/// What an access needs initialized, for its error's wording.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum InitializationRequiringAction {
    Borrow,
    MatchOn,
    Use,
    // rustc's `Assignment`, assigning to a field of a type with a
    // destructor, waits for `Drop` (milestone 6).
    PartialAssignment,
}

impl InitializationRequiringAction {
    fn as_noun(self) -> &'static str {
        match self {
            InitializationRequiringAction::Borrow => "borrow",
            // No good noun.
            InitializationRequiringAction::MatchOn | InitializationRequiringAction::Use => "use",
            InitializationRequiringAction::PartialAssignment => "assign to part",
        }
    }

    fn as_general_verb_in_past_tense(self) -> &'static str {
        match self {
            InitializationRequiringAction::Borrow
            | InitializationRequiringAction::MatchOn
            | InitializationRequiringAction::Use => "used",
            InitializationRequiringAction::PartialAssignment => "partially assigned",
        }
    }
}

/// Whether an access reads or writes (rustc's `ReadOrWrite`). How deep it
/// goes (rustc's `AccessDepth`) matters only for borrow conflicts, and
/// comes with them (part 3), as do activations of two-phase borrows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReadOrWrite {
    Read,
    Write(WriteKind),
    /// The reservation of a two-phase borrow, a read until it is
    /// activated, but checked for permission as the write it will be.
    Reservation(WriteKind),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum WriteKind {
    StorageDeadOrDrop,
    Replace,
    MutableBorrow,
    Mutate,
    Move,
}

/// Whether an access may change an immutable local itself (rustc's
/// `LocalMutationIsAllowed`; its `ExceptUpvars` comes with closures).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LocalMutationIsAllowed {
    Yes,
    No,
}

pub(crate) struct MirBorrowckCtxt<'b, 'cx> {
    cx: &'b mut TyCx<'cx>,
    file: FileId,
    body: &'b Body,
    move_data: &'b MoveData,
    graph: BodyGraph<'b>,
    dominators: crate::graph::dominators::Dominators,
    /// The accesses an error was reported for, so as to report each once.
    access_place_error_reported: FxHashSet<(Place, TextRange)>,
    /// The locals an uninitialized use was reported for, so as to report
    /// each once.
    uninitialized_error_reported: FxHashSet<Local>,
    /// The `mut` locals that are mutated, for the `unused_mut` lint.
    used_mut: BTreeSet<Local>,
    /// The name of each local the code names.
    local_names: Vec<Option<bluing_hir::Name>>,
    diags: DiagnosticsBuffer,
    /// The moves out of what cannot be moved out of, reported together.
    move_errors: Vec<move_errors::MoveError>,
    env: &'b BodyEnv,
}

impl<'b, 'cx> MirBorrowckCtxt<'b, 'cx> {
    fn new(
        cx: &'b mut TyCx<'cx>,
        env: &'b BodyEnv,
        file: FileId,
        body: &'b Body,
        move_data: &'b MoveData,
    ) -> Self {
        let graph = BodyGraph::new(body);
        let dominators = crate::graph::dominators::dominators(&graph);
        let mut local_names = vec![None; body.local_decls.len()];
        for info in &body.var_debug_info {
            local_names[info.local.index()] = Some(info.name.clone());
        }
        MirBorrowckCtxt {
            cx,
            file,
            body,
            move_data,
            graph,
            dominators,
            access_place_error_reported: FxHashSet::default(),
            uninitialized_error_reported: FxHashSet::default(),
            used_mut: BTreeSet::new(),
            local_names,
            diags: DiagnosticsBuffer::default(),
            move_errors: Vec::new(),
            env,
        }
    }

    /// Checks an access to `place`: that it may be written, if it is a
    /// write (and, with part 3, that no borrow conflicts with it).
    fn access_place(
        &mut self,
        (place, range): (&Place, TextRange),
        rw: ReadOrWrite,
        is_local_mutation_allowed: LocalMutationIsAllowed,
        state: &BorrowckDomain,
    ) {
        if self
            .access_place_error_reported
            .contains(&(place.clone(), range))
        {
            // A mutation the error was for still uses the `mut` the fix
            // would add.
            if rw == ReadOrWrite::Write(WriteKind::Mutate)
                && let Ok(root_place) = self.is_mutable(place, is_local_mutation_allowed)
            {
                self.add_used_mut(root_place, state);
            }
            return;
        }
        let mutability_error =
            self.check_access_permissions((place, range), rw, is_local_mutation_allowed, state);
        if mutability_error {
            self.access_place_error_reported
                .insert((place.clone(), range));
        }
    }

    fn mutate_place(
        &mut self,
        location: Location,
        (place, range): (&Place, TextRange),
        state: &BorrowckDomain,
    ) {
        // Writing to `P[i]` or `*P` needs `P` initialized.
        self.check_if_assigned_path_is_moved(location, (place, range), state);
        self.access_place(
            (place, range),
            ReadOrWrite::Write(WriteKind::Mutate),
            LocalMutationIsAllowed::No,
            state,
        );
    }

    fn consume_rvalue(
        &mut self,
        location: Location,
        (rvalue, range): (&Rvalue, TextRange),
        state: &BorrowckDomain,
    ) {
        match rvalue {
            Rvalue::Ref(kind, place) => {
                let rw = match kind {
                    BorrowKind::Shared | BorrowKind::Fake(_) => ReadOrWrite::Read,
                    BorrowKind::Mut {
                        kind: MutBorrowKind::TwoPhaseBorrow,
                    } => ReadOrWrite::Reservation(WriteKind::MutableBorrow),
                    BorrowKind::Mut { .. } => ReadOrWrite::Write(WriteKind::MutableBorrow),
                };
                self.access_place((place, range), rw, LocalMutationIsAllowed::No, state);
                let action = if *kind == BorrowKind::Fake(FakeBorrowKind::Shallow) {
                    InitializationRequiringAction::MatchOn
                } else {
                    InitializationRequiringAction::Borrow
                };
                self.check_if_path_or_subpath_is_moved(location, action, (place, range), state);
            }
            Rvalue::RawPtr(kind, place) => {
                let rw = match kind {
                    RawPtrKind::Mut => ReadOrWrite::Write(WriteKind::MutableBorrow),
                    RawPtrKind::Const | RawPtrKind::FakeForPtrMetadata => ReadOrWrite::Read,
                };
                self.access_place((place, range), rw, LocalMutationIsAllowed::No, state);
                self.check_if_path_or_subpath_is_moved(
                    location,
                    InitializationRequiringAction::Borrow,
                    (place, range),
                    state,
                );
            }
            Rvalue::Use(operand, _)
            | Rvalue::Repeat(operand, _)
            | Rvalue::UnaryOp(_, operand)
            | Rvalue::Cast(_, operand, _) => {
                self.consume_operand(location, (operand, range), state)
            }
            Rvalue::Discriminant(place) => {
                self.access_place(
                    (place, range),
                    ReadOrWrite::Read,
                    LocalMutationIsAllowed::No,
                    state,
                );
                self.check_if_path_or_subpath_is_moved(
                    location,
                    InitializationRequiringAction::Use,
                    (place, range),
                    state,
                );
            }
            Rvalue::BinaryOp(_, operands) => {
                self.consume_operand(location, (&operands.0, range), state);
                self.consume_operand(location, (&operands.1, range), state);
            }
            Rvalue::Aggregate(_, operands) => {
                for operand in operands {
                    self.consume_operand(location, (operand, range), state);
                }
            }
            Rvalue::CopyForDeref(_) => unreachable!("no deref temporaries before borrow checking"),
        }
    }

    fn consume_operand(
        &mut self,
        location: Location,
        (operand, range): (&Operand, TextRange),
        state: &BorrowckDomain,
    ) {
        match operand {
            Operand::Copy(place) => {
                self.access_place(
                    (place, range),
                    ReadOrWrite::Read,
                    LocalMutationIsAllowed::No,
                    state,
                );
                self.check_if_path_or_subpath_is_moved(
                    location,
                    InitializationRequiringAction::Use,
                    (place, range),
                    state,
                );
            }
            Operand::Move(place) => {
                // Whether it makes sense to move out of the place.
                self.check_movable_place(location, place);
                self.access_place(
                    (place, range),
                    ReadOrWrite::Write(WriteKind::Move),
                    LocalMutationIsAllowed::Yes,
                    state,
                );
                self.check_if_path_or_subpath_is_moved(
                    location,
                    InitializationRequiringAction::Use,
                    (place, range),
                    state,
                );
            }
            Operand::Constant(_) => {}
        }
    }
}

impl ResultsVisitor<Borrowck<'_>> for MirBorrowckCtxt<'_, '_> {
    fn visit_after_early_statement_effect(
        &mut self,
        state: &BorrowckDomain,
        statement: &Statement,
        location: Location,
    ) {
        let range = statement.source_info.range;
        match &statement.kind {
            StatementKind::Assign(lhs, rhs) => {
                self.consume_rvalue(location, (rhs, range), state);
                self.mutate_place(location, (lhs, range), state);
            }
            // A read for a match accesses no memory, but its place must
            // be initialized: this is what rejects `let x: !; match x {}`.
            StatementKind::FakeRead(_, place) => self.check_if_path_or_subpath_is_moved(
                location,
                InitializationRequiringAction::Use,
                (place, range),
                state,
            ),
            // Only liveness and unsafety checking look at mentions, and
            // storage starting changes nothing here.
            StatementKind::PlaceMention(_) | StatementKind::StorageLive(_) => {}
            &StatementKind::StorageDead(local) => self.access_place(
                (&Place::local(local), range),
                ReadOrWrite::Write(WriteKind::StorageDeadOrDrop),
                LocalMutationIsAllowed::Yes,
                state,
            ),
            StatementKind::Nop => unreachable!("no `nop`s before borrow checking"),
        }
    }

    fn visit_after_early_terminator_effect(
        &mut self,
        state: &BorrowckDomain,
        terminator: &Terminator,
        location: Location,
    ) {
        let range = terminator.source_info.range;
        match &terminator.kind {
            TerminatorKind::SwitchInt { discr, .. } => {
                self.consume_operand(location, (discr, range), state)
            }
            TerminatorKind::Drop { place, replace, .. } => {
                let write = if *replace {
                    WriteKind::Replace
                } else {
                    WriteKind::StorageDeadOrDrop
                };
                self.access_place(
                    (place, range),
                    ReadOrWrite::Write(write),
                    LocalMutationIsAllowed::Yes,
                    state,
                );
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                self.consume_operand(location, (func, range), state);
                for arg in args {
                    self.consume_operand(location, (&arg.node, arg.range), state);
                }
                self.mutate_place(location, (destination, range), state);
            }
            TerminatorKind::Assert { cond, msg, .. } => {
                self.consume_operand(location, (cond, range), state);
                if let AssertKind::BoundsCheck { len, index } = &**msg {
                    self.consume_operand(location, (len, range), state);
                    self.consume_operand(location, (index, range), state);
                }
            }
            TerminatorKind::Goto { .. }
            | TerminatorKind::UnwindResume
            | TerminatorKind::Unreachable
            | TerminatorKind::Return
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. } => {}
        }
    }
}
