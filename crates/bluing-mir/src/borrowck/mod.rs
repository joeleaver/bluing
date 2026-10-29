//! Borrow checking, as rustc's `rustc_borrowck` (see "Milestone 5" in
//! DESIGN.md): the body after promotion is visited in reverse postorder
//! with the dataflow states at each point, and each access to a place is
//! checked: that what it reads was initialized and not moved out of.
//! Regions, borrows and their conflicts, moves out of what cannot be moved
//! out of, and mutability come in the later commits and parts of the
//! milestone.

mod diagnostics;
mod moves;
mod prefixes;
mod report;

use rustc_hash::FxHashSet;

use bluing_base::{Diagnostic, FileId, TextRange};
use bluing_ty::TyCx;

use self::diagnostics::DiagnosticsBuffer;
use crate::dataflow::impls::{EverInitializedPlaces, MaybeUninitializedPlaces};
use crate::dataflow::move_paths::{InitIndex, MoveData, MovePathIndex};
use crate::dataflow::{
    Analysis, DenseBitSet, JoinSemiLattice, Results, ResultsVisitor, TerminatorEdges, visit_results,
};
use crate::mir::{
    AssertKind, BasicBlock, Body, BodyGraph, BorrowKind, FakeBorrowKind, Local, Location, Operand,
    Place, Rvalue, Statement, StatementKind, Terminator, TerminatorKind,
};

/// Borrow checks `body` (of a body owner, after promotion, its source in
/// `file`); the errors found.
pub fn mir_borrowck(cx: &mut TyCx<'_>, file: FileId, body: &Body) -> Vec<Diagnostic> {
    let move_data = MoveData::gather_moves(cx, body, &mut |_, _| true);
    let mut results = flow_results(body, &move_data);
    let mut mbcx = MirBorrowckCtxt::new(cx, file, body, &move_data);
    visit_results(body, body.reverse_postorder(), &mut results, &mut mbcx);
    mbcx.emit_errors()
}

/// The analyses borrow checking visits with, iterated each on its own
/// and visited together (rustc's `get_flow_results`).
fn flow_results<'a>(body: &'a Body, move_data: &'a MoveData) -> Results<Borrowck<'a>> {
    let uninits = MaybeUninitializedPlaces::new(body, move_data).iterate_to_fixpoint(body);
    let ever_inits = EverInitializedPlaces::new(body, move_data).iterate_to_fixpoint(body);
    let entry_states = (uninits.entry_states.into_iter())
        .zip(ever_inits.entry_states)
        .map(|(uninits, ever_inits)| BorrowckDomain {
            uninits,
            ever_inits,
        })
        .collect();
    Results {
        analysis: Borrowck {
            uninits: uninits.analysis,
            ever_inits: ever_inits.analysis,
        },
        entry_states,
    }
}

/// The analyses borrow checking needs, applied together.
struct Borrowck<'a> {
    uninits: MaybeUninitializedPlaces<'a>,
    ever_inits: EverInitializedPlaces<'a>,
}

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct BorrowckDomain {
    /// The move paths that may be uninitialized.
    pub uninits: DenseBitSet<MovePathIndex>,
    /// The initializations that may have happened.
    pub ever_inits: DenseBitSet<InitIndex>,
}

impl JoinSemiLattice for BorrowckDomain {
    fn join(&mut self, _: &Self) -> bool {
        unreachable!("each analysis is iterated on its own");
    }
}

impl Analysis for Borrowck<'_> {
    type Domain = BorrowckDomain;
    type SwitchIntData = ();

    fn bottom_value(&self, body: &Body) -> BorrowckDomain {
        BorrowckDomain {
            uninits: self.uninits.bottom_value(body),
            ever_inits: self.ever_inits.bottom_value(body),
        }
    }

    fn initialize_start_block(&mut self, _: &Body, _: &mut BorrowckDomain) {
        unreachable!("each analysis is iterated on its own");
    }

    fn apply_early_statement_effect(
        &mut self,
        state: &mut BorrowckDomain,
        statement: &Statement,
        location: Location,
    ) {
        (self.uninits).apply_early_statement_effect(&mut state.uninits, statement, location);
        (self.ever_inits).apply_early_statement_effect(&mut state.ever_inits, statement, location);
    }

    fn apply_primary_statement_effect(
        &mut self,
        state: &mut BorrowckDomain,
        statement: &Statement,
        location: Location,
    ) {
        (self.uninits).apply_primary_statement_effect(&mut state.uninits, statement, location);
        (self.ever_inits).apply_primary_statement_effect(
            &mut state.ever_inits,
            statement,
            location,
        );
    }

    fn apply_early_terminator_effect(
        &mut self,
        state: &mut BorrowckDomain,
        terminator: &Terminator,
        location: Location,
    ) {
        (self.uninits).apply_early_terminator_effect(&mut state.uninits, terminator, location);
        (self.ever_inits).apply_early_terminator_effect(
            &mut state.ever_inits,
            terminator,
            location,
        );
    }

    fn apply_primary_terminator_effect<'m>(
        &mut self,
        state: &mut BorrowckDomain,
        terminator: &'m Terminator,
        location: Location,
    ) -> TerminatorEdges<'m> {
        (self.uninits).apply_primary_terminator_effect(&mut state.uninits, terminator, location);
        (self.ever_inits).apply_primary_terminator_effect(
            &mut state.ever_inits,
            terminator,
            location,
        );
        TerminatorEdges::None
    }

    fn apply_call_return_effect(&mut self, _: &mut BorrowckDomain, _: BasicBlock, _: &Place) {
        unreachable!("each analysis is iterated on its own");
    }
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

pub(crate) struct MirBorrowckCtxt<'b, 'cx> {
    cx: &'b mut TyCx<'cx>,
    file: FileId,
    body: &'b Body,
    move_data: &'b MoveData,
    graph: BodyGraph<'b>,
    dominators: crate::graph::dominators::Dominators,
    /// The locals an uninitialized use was reported for, so as to report
    /// each once.
    uninitialized_error_reported: FxHashSet<Local>,
    /// The name of each local the code names.
    local_names: Vec<Option<bluing_hir::Name>>,
    diags: DiagnosticsBuffer,
}

impl<'b, 'cx> MirBorrowckCtxt<'b, 'cx> {
    fn new(cx: &'b mut TyCx<'cx>, file: FileId, body: &'b Body, move_data: &'b MoveData) -> Self {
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
            uninitialized_error_reported: FxHashSet::default(),
            local_names,
            diags: DiagnosticsBuffer::default(),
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
    }

    fn consume_rvalue(
        &mut self,
        location: Location,
        (rvalue, range): (&Rvalue, TextRange),
        state: &BorrowckDomain,
    ) {
        match rvalue {
            Rvalue::Ref(kind, place) => {
                let action = if *kind == BorrowKind::Fake(FakeBorrowKind::Shallow) {
                    InitializationRequiringAction::MatchOn
                } else {
                    InitializationRequiringAction::Borrow
                };
                self.check_if_path_or_subpath_is_moved(location, action, (place, range), state);
            }
            Rvalue::RawPtr(_, place) => self.check_if_path_or_subpath_is_moved(
                location,
                InitializationRequiringAction::Borrow,
                (place, range),
                state,
            ),
            Rvalue::Use(operand, _)
            | Rvalue::Repeat(operand, _)
            | Rvalue::UnaryOp(_, operand)
            | Rvalue::Cast(_, operand, _) => {
                self.consume_operand(location, (operand, range), state)
            }
            Rvalue::Discriminant(place) => self.check_if_path_or_subpath_is_moved(
                location,
                InitializationRequiringAction::Use,
                (place, range),
                state,
            ),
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
            // Whether the place was moved out of, whether it is copied or
            // moved.
            Operand::Copy(place) | Operand::Move(place) => self.check_if_path_or_subpath_is_moved(
                location,
                InitializationRequiringAction::Use,
                (place, range),
                state,
            ),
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
            // storage starting changes nothing here; what ends storage
            // affects only borrows (part 3).
            StatementKind::PlaceMention(_)
            | StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_) => {}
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
            // What a drop writes affects only borrows (part 3).
            TerminatorKind::Drop { .. }
            | TerminatorKind::Goto { .. }
            | TerminatorKind::UnwindResume
            | TerminatorKind::Unreachable
            | TerminatorKind::Return
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. } => {}
        }
    }
}
