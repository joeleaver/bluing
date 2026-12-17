//! The dataflow borrow checking visits with, as rustc's `dataflow.rs`
//! combines it: each analysis iterated on its own, their states applied
//! together during the visit. (Borrows join them in part 3.)

use crate::dataflow::impls::{EverInitializedPlaces, MaybeUninitializedPlaces};
use crate::dataflow::move_paths::{InitIndex, MoveData, MovePathIndex};
use crate::dataflow::{Analysis, DenseBitSet, JoinSemiLattice, Results, TerminatorEdges};
use crate::mir::{BasicBlock, Body, Location, Place, Statement, Terminator};

/// The analyses borrow checking visits with, iterated each on its own
/// and visited together (rustc's `get_flow_results`).
pub(super) fn flow_results<'a>(body: &'a Body, move_data: &'a MoveData) -> Results<Borrowck<'a>> {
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
pub(super) struct Borrowck<'a> {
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
