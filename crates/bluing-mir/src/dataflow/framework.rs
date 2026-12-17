//! rustc's dataflow framework (`rustc_mir_dataflow::framework`), forward
//! analyses only (backward ones come with liveness, milestone 5, part
//! 2): an analysis says what each statement and terminator does to its
//! state, before (early) and as (primary) it runs, and what a call's
//! return edge and the edges of a `switchInt` add; iterating gives the
//! state on entry to each block at the fixpoint, from which the cursor
//! and the results visitor recompute the state at any point.

use super::lattice::{JoinSemiLattice, WorkQueue};
use crate::mir::{
    BasicBlock, BasicBlockData, Body, Location, Operand, Place, START_BLOCK, Statement,
    SwitchTargets, Terminator, TerminatorKind, UnwindAction,
};

/// Where control goes after a terminator, as the analysis sees it.
pub enum TerminatorEdges<'m> {
    None,
    Single(BasicBlock),
    Double(BasicBlock, BasicBlock),
    /// A call: the cleanup edge before it returns, the return edge with
    /// `place` assigned.
    AssignOnReturn {
        return_: Option<BasicBlock>,
        cleanup: Option<BasicBlock>,
        place: &'m Place,
    },
    SwitchInt {
        targets: &'m SwitchTargets,
        discr: &'m Operand,
    },
}

/// Every edge of `terminator` (rustc's `TerminatorKind::edges`).
pub fn edges(terminator: &Terminator) -> TerminatorEdges<'_> {
    let with_unwind = |target: BasicBlock, unwind: &UnwindAction| match unwind {
        UnwindAction::Cleanup(unwind) => TerminatorEdges::Double(target, *unwind),
        UnwindAction::Continue | UnwindAction::Terminate | UnwindAction::Unreachable => {
            TerminatorEdges::Single(target)
        }
    };
    match &terminator.kind {
        TerminatorKind::Return | TerminatorKind::UnwindResume | TerminatorKind::Unreachable => {
            TerminatorEdges::None
        }
        TerminatorKind::Goto { target } => TerminatorEdges::Single(*target),
        TerminatorKind::Assert { target, unwind, .. }
        | TerminatorKind::Drop { target, unwind, .. }
        | TerminatorKind::FalseUnwind {
            real_target: target,
            unwind,
        } => with_unwind(*target, unwind),
        TerminatorKind::FalseEdge {
            real_target,
            imaginary_target,
        } => TerminatorEdges::Double(*real_target, *imaginary_target),
        TerminatorKind::Call {
            destination,
            target,
            unwind,
            ..
        } => TerminatorEdges::AssignOnReturn {
            return_: *target,
            cleanup: match unwind {
                UnwindAction::Cleanup(block) => Some(*block),
                _ => None,
            },
            place: destination,
        },
        TerminatorKind::SwitchInt { discr, targets } => {
            TerminatorEdges::SwitchInt { targets, discr }
        }
    }
}

/// Which edge of a `switchInt` an edge effect is for.
#[derive(Clone, Copy, Debug)]
pub enum SwitchTargetIndex {
    /// The edge of the `n`th value.
    Normal(usize),
    Otherwise,
}

/// A forward dataflow analysis. Its methods take `&mut self`, as rustc's
/// did, since some analyses ask the type context as they go.
pub trait Analysis {
    type Domain: Clone + JoinSemiLattice;
    /// What an analysis knows of a `switchInt` to give each edge its
    /// effect.
    type SwitchIntData;

    /// The state of a block nothing flows into yet.
    fn bottom_value(&self, body: &Body) -> Self::Domain;

    fn initialize_start_block(&mut self, body: &Body, state: &mut Self::Domain);

    fn apply_early_statement_effect(
        &mut self,
        _state: &mut Self::Domain,
        _statement: &Statement,
        _location: Location,
    ) {
    }

    fn apply_primary_statement_effect(
        &mut self,
        state: &mut Self::Domain,
        statement: &Statement,
        location: Location,
    );

    fn apply_early_terminator_effect(
        &mut self,
        _state: &mut Self::Domain,
        _terminator: &Terminator,
        _location: Location,
    ) {
    }

    /// The terminator's effect, and the edges it may take.
    fn apply_primary_terminator_effect<'m>(
        &mut self,
        _state: &mut Self::Domain,
        terminator: &'m Terminator,
        _location: Location,
    ) -> TerminatorEdges<'m> {
        edges(terminator)
    }

    /// What returning from the call that ends `block` does.
    fn apply_call_return_effect(
        &mut self,
        _state: &mut Self::Domain,
        _block: BasicBlock,
        _place: &Place,
    ) {
    }

    /// Data for edge effects of the `switchInt` that ends `block`, if the
    /// analysis has any.
    fn get_switch_int_data(
        &mut self,
        _block: BasicBlock,
        _targets: &SwitchTargets,
        _discr: &Operand,
    ) -> Option<Self::SwitchIntData> {
        None
    }

    fn apply_switch_int_edge_effect(
        &mut self,
        _state: &mut Self::Domain,
        _data: &mut Self::SwitchIntData,
        _target: SwitchTargetIndex,
    ) {
        unreachable!("an analysis with switch data has edge effects");
    }

    /// The state on entry to each block at the fixpoint: blocks are
    /// visited in reverse postorder, then again while what flows into
    /// them changes.
    fn iterate_to_fixpoint(mut self, body: &Body) -> Results<Self>
    where
        Self: Sized,
    {
        let mut entry_states: Vec<Self::Domain> = (0..body.basic_blocks.len())
            .map(|_| self.bottom_value(body))
            .collect();
        self.initialize_start_block(body, &mut entry_states[START_BLOCK.index()]);
        let mut dirty_queue: WorkQueue<BasicBlock> = WorkQueue::with_none(body.basic_blocks.len());
        for block in body.reverse_postorder() {
            dirty_queue.insert(block);
        }
        let mut state = self.bottom_value(body);
        while let Some(block) = dirty_queue.pop() {
            state.clone_from(&entry_states[block.index()]);
            apply_effects_in_block(
                &mut self,
                body,
                &mut state,
                block,
                body.block(block),
                |target, state| {
                    if entry_states[target.index()].join(state) {
                        dirty_queue.insert(target);
                    }
                },
            );
        }
        Results {
            analysis: self,
            entry_states,
        }
    }
}

/// An analysis with its state on entry to each block.
pub struct Results<A: Analysis> {
    pub analysis: A,
    pub entry_states: Vec<A::Domain>,
}

/// Applies the effects of `block` to `state`, and passes the state each
/// edge carries to `propagate`.
fn apply_effects_in_block<A: Analysis>(
    analysis: &mut A,
    body: &Body,
    state: &mut A::Domain,
    block: BasicBlock,
    block_data: &BasicBlockData,
    mut propagate: impl FnMut(BasicBlock, &A::Domain),
) {
    for (statement_index, statement) in block_data.statements.iter().enumerate() {
        let location = Location {
            block,
            statement_index,
        };
        analysis.apply_early_statement_effect(state, statement, location);
        analysis.apply_primary_statement_effect(state, statement, location);
    }
    let terminator = block_data.terminator();
    let location = body.terminator_loc(block);
    analysis.apply_early_terminator_effect(state, terminator, location);
    match analysis.apply_primary_terminator_effect(state, terminator, location) {
        TerminatorEdges::None => {}
        TerminatorEdges::Single(target) => propagate(target, state),
        TerminatorEdges::Double(target, unwind) => {
            propagate(target, state);
            propagate(unwind, state);
        }
        TerminatorEdges::AssignOnReturn {
            return_,
            cleanup,
            place,
        } => {
            // The cleanup edge first: the call has not returned there.
            if let Some(cleanup) = cleanup {
                propagate(cleanup, state);
            }
            if let Some(target) = return_ {
                analysis.apply_call_return_effect(state, block, place);
                propagate(target, state);
            }
        }
        TerminatorEdges::SwitchInt { targets, discr } => {
            match analysis.get_switch_int_data(block, targets, discr) {
                Some(mut data) => {
                    let mut edge = analysis.bottom_value(body);
                    for (index, &(_, target)) in targets.values.iter().enumerate() {
                        edge.clone_from(state);
                        analysis.apply_switch_int_edge_effect(
                            &mut edge,
                            &mut data,
                            SwitchTargetIndex::Normal(index),
                        );
                        propagate(target, &edge);
                    }
                    // The otherwise edge last, on the state itself.
                    analysis.apply_switch_int_edge_effect(
                        state,
                        &mut data,
                        SwitchTargetIndex::Otherwise,
                    );
                    propagate(targets.otherwise, state);
                }
                None => {
                    for &(_, target) in &targets.values {
                        propagate(target, state);
                    }
                    propagate(targets.otherwise, state);
                }
            }
        }
    }
}

/// What sees the state at each point of the blocks visited, after each
/// effect (rustc's `ResultsVisitor`).
pub trait ResultsVisitor<A: Analysis> {
    fn visit_after_early_statement_effect(
        &mut self,
        _state: &A::Domain,
        _statement: &Statement,
        _location: Location,
    ) {
    }

    fn visit_after_primary_statement_effect(
        &mut self,
        _state: &A::Domain,
        _statement: &Statement,
        _location: Location,
    ) {
    }

    fn visit_after_early_terminator_effect(
        &mut self,
        _state: &A::Domain,
        _terminator: &Terminator,
        _location: Location,
    ) {
    }

    fn visit_after_primary_terminator_effect(
        &mut self,
        _state: &A::Domain,
        _terminator: &Terminator,
        _location: Location,
    ) {
    }
}

/// Visits `blocks` of `body` (each reachable) with the states `results`
/// give, in order.
pub fn visit_results<A: Analysis>(
    body: &Body,
    blocks: impl IntoIterator<Item = BasicBlock>,
    results: &mut Results<A>,
    vis: &mut impl ResultsVisitor<A>,
) {
    let mut state = results.analysis.bottom_value(body);
    for block in blocks {
        let block_data = body.block(block);
        state.clone_from(&results.entry_states[block.index()]);
        let analysis = &mut results.analysis;
        for (statement_index, statement) in block_data.statements.iter().enumerate() {
            let location = Location {
                block,
                statement_index,
            };
            analysis.apply_early_statement_effect(&mut state, statement, location);
            vis.visit_after_early_statement_effect(&state, statement, location);
            analysis.apply_primary_statement_effect(&mut state, statement, location);
            vis.visit_after_primary_statement_effect(&state, statement, location);
        }
        let location = body.terminator_loc(block);
        let terminator = block_data.terminator();
        analysis.apply_early_terminator_effect(&mut state, terminator, location);
        vis.visit_after_early_terminator_effect(&state, terminator, location);
        analysis.apply_primary_terminator_effect(&mut state, terminator, location);
        vis.visit_after_primary_terminator_effect(&state, terminator, location);
    }
}

/// The state of an analysis at any point of a body, from its results
/// (rustc's `ResultsCursor`): seeking forward within a block applies only
/// the effects in between, anything else starts from the block's entry.
pub struct ResultsCursor<'b, A: Analysis> {
    body: &'b Body,
    results: Results<A>,
    state: A::Domain,
    /// The block the state is in, and the last effect applied in it (the
    /// statement index, and whether its primary effect too), if any.
    pos: Option<(BasicBlock, Option<(usize, bool)>)>,
}

impl<'b, A: Analysis> ResultsCursor<'b, A> {
    pub fn new(body: &'b Body, results: Results<A>) -> Self {
        let state = results.analysis.bottom_value(body);
        ResultsCursor {
            body,
            results,
            state,
            pos: None,
        }
    }

    pub fn get(&self) -> &A::Domain {
        &self.state
    }

    pub fn analysis(&self) -> &A {
        &self.results.analysis
    }

    pub fn results(&self) -> &Results<A> {
        &self.results
    }

    pub fn into_results(self) -> Results<A> {
        self.results
    }

    pub fn seek_to_block_start(&mut self, block: BasicBlock) {
        self.state
            .clone_from(&self.results.entry_states[block.index()]);
        self.pos = Some((block, None));
    }

    /// The state before `target`'s primary effect (after its early one).
    pub fn seek_before_primary_effect(&mut self, target: Location) {
        self.seek_after(target, false)
    }

    pub fn seek_after_primary_effect(&mut self, target: Location) {
        self.seek_after(target, true)
    }

    fn seek_after(&mut self, target: Location, primary: bool) {
        let terminator_index = self.body.block(target.block).statements.len();
        assert!(target.statement_index <= terminator_index);
        let wanted = (target.statement_index, primary);
        // The next effect to apply: (statement index, primary).
        let mut next = match self.pos {
            Some((block, Some(current))) if block == target.block && current <= wanted => {
                if current == wanted {
                    return;
                }
                match current {
                    (index, false) => (index, true),
                    (index, true) => (index + 1, false),
                }
            }
            Some((block, None)) if block == target.block => (0, false),
            _ => {
                self.seek_to_block_start(target.block);
                (0, false)
            }
        };
        let block_data = self.body.block(target.block);
        let analysis = &mut self.results.analysis;
        loop {
            let location = Location {
                block: target.block,
                statement_index: next.0,
            };
            match (next.0 == terminator_index, next.1) {
                (false, false) => analysis.apply_early_statement_effect(
                    &mut self.state,
                    &block_data.statements[next.0],
                    location,
                ),
                (false, true) => analysis.apply_primary_statement_effect(
                    &mut self.state,
                    &block_data.statements[next.0],
                    location,
                ),
                (true, false) => analysis.apply_early_terminator_effect(
                    &mut self.state,
                    block_data.terminator(),
                    location,
                ),
                (true, true) => {
                    analysis.apply_primary_terminator_effect(
                        &mut self.state,
                        block_data.terminator(),
                        location,
                    );
                }
            }
            if next == wanted {
                break;
            }
            next = match next {
                (index, false) => (index, true),
                (index, true) => (index + 1, false),
            };
        }
        self.pos = Some((target.block, Some(wanted)));
    }
}
