//! The initialization analyses, as rustc's `impls/initialized.rs`:
//! which move paths may be initialized (`MaybeInitializedPlaces`), which
//! may not be (`MaybeUninitializedPlaces`), and which initializations
//! may have happened (`EverInitializedPlaces`), at each point. All are
//! gen/kill analyses joined by union. Matching on an enum's discriminant
//! tells which variant's fields may be initialized on each edge (rustc's
//! precise enum drop elaboration, on by default), for the analyses
//! configured for it.

use super::Idx;
use super::drop_flag_effects::{
    DropFlagState, EnumSwitch, EnumSwitches, InactiveVariants,
    drop_flag_effects_for_function_entry, drop_flag_effects_for_location, on_all_children_bits,
    on_all_inactive_variants, on_lookup_result_bits,
};
use super::framework::{Analysis, SwitchTargetIndex, TerminatorEdges, edges};
use super::lattice::{DenseBitSet, GenKill, MaybeReachable};
use super::move_paths::{InitIndex, InitKind, LookupResult, MoveData, MovePathIndex};
use crate::mir::{
    BasicBlock, Body, BorrowKind, Location, Operand, Place, Rvalue, Statement, StatementKind,
    SwitchTargets, Terminator, TerminatorKind, UnwindAction,
};

pub struct MaybeInitializedPlaces<'a> {
    body: &'a Body,
    move_data: &'a MoveData,
    switches: &'a EnumSwitches,
    exclude_inactive_in_otherwise: bool,
    skip_unreachable_unwind: bool,
}

impl<'a> MaybeInitializedPlaces<'a> {
    pub fn new(body: &'a Body, move_data: &'a MoveData, switches: &'a EnumSwitches) -> Self {
        MaybeInitializedPlaces {
            body,
            move_data,
            switches,
            exclude_inactive_in_otherwise: false,
            skip_unreachable_unwind: false,
        }
    }

    /// The otherwise edge of an enum's `switchInt` also rules out the
    /// variants of its values.
    pub fn exclude_inactive_in_otherwise(mut self) -> Self {
        self.exclude_inactive_in_otherwise = true;
        self
    }

    /// A `drop` that drops nothing does not unwind.
    pub fn skipping_unreachable_unwind(mut self) -> Self {
        self.skip_unreachable_unwind = true;
        self
    }

    pub fn move_data(&self) -> &'a MoveData {
        self.move_data
    }

    /// Whether dropping `place` drops nothing in `state`, so cannot
    /// unwind.
    pub fn is_unwind_dead(
        &self,
        place: &Place,
        state: &MaybeReachable<DenseBitSet<MovePathIndex>>,
    ) -> bool {
        let LookupResult::Exact(path) = self.move_data.rev_lookup.find(place) else {
            return false;
        };
        let mut maybe_live = false;
        on_all_children_bits(self.move_data, path, &mut |child| {
            maybe_live |= state.contains(child);
        });
        !maybe_live
    }
}

fn update_init(state: &mut impl GenKill<MovePathIndex>, path: MovePathIndex, value: DropFlagState) {
    match value {
        DropFlagState::Absent => state.kill(path),
        DropFlagState::Present => state.gen_(path),
    }
}

fn update_uninit(
    state: &mut impl GenKill<MovePathIndex>,
    path: MovePathIndex,
    value: DropFlagState,
) {
    match value {
        DropFlagState::Absent => state.gen_(path),
        DropFlagState::Present => state.kill(path),
    }
}

impl<'a> Analysis for MaybeInitializedPlaces<'a> {
    type Domain = MaybeReachable<DenseBitSet<MovePathIndex>>;
    type SwitchIntData = &'a EnumSwitch;

    fn bottom_value(&self, _: &Body) -> Self::Domain {
        MaybeReachable::Unreachable
    }

    fn initialize_start_block(&mut self, _: &Body, state: &mut Self::Domain) {
        *state = MaybeReachable::Reachable(DenseBitSet::new_empty(self.move_data.move_paths.len()));
        drop_flag_effects_for_function_entry(self.body, self.move_data, &mut |path, value| {
            debug_assert_eq!(value, DropFlagState::Present);
            state.gen_(path);
        });
    }

    fn apply_primary_statement_effect(
        &mut self,
        state: &mut Self::Domain,
        statement: &Statement,
        location: Location,
    ) {
        drop_flag_effects_for_location(self.body, self.move_data, location, &mut |path, value| {
            update_init(state, path, value)
        });
        // A mutable borrow may initialize what it borrows (with precise
        // enum drop elaboration).
        if let StatementKind::Assign(
            _,
            Rvalue::Ref(BorrowKind::Mut { .. }, place) | Rvalue::RawPtr(_, place),
        ) = &statement.kind
            && let LookupResult::Exact(path) = self.move_data.rev_lookup.find(place)
        {
            on_all_children_bits(self.move_data, path, &mut |child| state.gen_(child));
        }
    }

    fn apply_primary_terminator_effect<'m>(
        &mut self,
        state: &mut Self::Domain,
        terminator: &'m Terminator,
        location: Location,
    ) -> TerminatorEdges<'m> {
        let mut edges = edges(terminator);
        if self.skip_unreachable_unwind
            && let TerminatorKind::Drop {
                target,
                unwind: UnwindAction::Cleanup(_),
                place,
                ..
            } = &terminator.kind
            && self.is_unwind_dead(place, state)
        {
            edges = TerminatorEdges::Single(*target);
        }
        drop_flag_effects_for_location(self.body, self.move_data, location, &mut |path, value| {
            update_init(state, path, value)
        });
        edges
    }

    fn apply_call_return_effect(&mut self, state: &mut Self::Domain, _: BasicBlock, place: &Place) {
        let lookup = self.move_data.rev_lookup.find(place);
        on_lookup_result_bits(self.move_data, lookup, &mut |path| state.gen_(path));
    }

    fn get_switch_int_data(
        &mut self,
        block: BasicBlock,
        _: &SwitchTargets,
        _: &Operand,
    ) -> Option<&'a EnumSwitch> {
        self.switches.get(block)
    }

    fn apply_switch_int_edge_effect(
        &mut self,
        state: &mut Self::Domain,
        data: &mut &'a EnumSwitch,
        target: SwitchTargetIndex,
    ) {
        let inactive = match target {
            SwitchTargetIndex::Normal(index) => InactiveVariants::Active(data.variants[index]),
            SwitchTargetIndex::Otherwise if self.exclude_inactive_in_otherwise => {
                InactiveVariants::Inactives(&data.variants)
            }
            SwitchTargetIndex::Otherwise => return,
        };
        on_all_inactive_variants(self.move_data, &data.enum_place, &inactive, &mut |path| {
            state.kill(path)
        });
    }
}

pub struct MaybeUninitializedPlaces<'a> {
    body: &'a Body,
    move_data: &'a MoveData,
    /// The enum switches, when inactive variants are marked uninitialized.
    switches: Option<&'a EnumSwitches>,
    include_inactive_in_otherwise: bool,
    /// The `drop`s known not to unwind, by block.
    skip_unreachable_unwind: DenseBitSet<BasicBlock>,
}

impl<'a> MaybeUninitializedPlaces<'a> {
    pub fn new(body: &'a Body, move_data: &'a MoveData) -> Self {
        MaybeUninitializedPlaces {
            body,
            move_data,
            switches: None,
            include_inactive_in_otherwise: false,
            skip_unreachable_unwind: DenseBitSet::new_empty(body.basic_blocks.len()),
        }
    }

    /// The fields of the variants an enum's `switchInt` edge rules out
    /// are uninitialized there.
    pub fn mark_inactive_variants_as_uninit(mut self, switches: &'a EnumSwitches) -> Self {
        self.switches = Some(switches);
        self
    }

    pub fn include_inactive_in_otherwise(mut self) -> Self {
        self.include_inactive_in_otherwise = true;
        self
    }

    pub fn skipping_unreachable_unwind(
        mut self,
        unreachable_unwind: DenseBitSet<BasicBlock>,
    ) -> Self {
        self.skip_unreachable_unwind = unreachable_unwind;
        self
    }

    pub fn move_data(&self) -> &'a MoveData {
        self.move_data
    }
}

impl<'a> Analysis for MaybeUninitializedPlaces<'a> {
    type Domain = DenseBitSet<MovePathIndex>;
    type SwitchIntData = &'a EnumSwitch;

    fn bottom_value(&self, _: &Body) -> Self::Domain {
        DenseBitSet::new_empty(self.move_data.move_paths.len())
    }

    // Everything is uninitialized on entry but the arguments.
    fn initialize_start_block(&mut self, _: &Body, state: &mut Self::Domain) {
        state.insert_all();
        drop_flag_effects_for_function_entry(self.body, self.move_data, &mut |path, value| {
            debug_assert_eq!(value, DropFlagState::Present);
            state.remove(path);
        });
    }

    fn apply_primary_statement_effect(
        &mut self,
        state: &mut Self::Domain,
        _: &Statement,
        location: Location,
    ) {
        drop_flag_effects_for_location(self.body, self.move_data, location, &mut |path, value| {
            update_uninit(state, path, value)
        });
        // Unlike the initialized analysis, a mutable borrow does not
        // initialize: that would make borrowing an uninitialized place
        // look fine.
    }

    fn apply_primary_terminator_effect<'m>(
        &mut self,
        state: &mut Self::Domain,
        terminator: &'m Terminator,
        location: Location,
    ) -> TerminatorEdges<'m> {
        drop_flag_effects_for_location(self.body, self.move_data, location, &mut |path, value| {
            update_uninit(state, path, value)
        });
        if self.skip_unreachable_unwind.contains(location.block) {
            let TerminatorKind::Drop {
                target,
                unwind: UnwindAction::Cleanup(_),
                ..
            } = &terminator.kind
            else {
                unreachable!("only a drop unwinding to a cleanup block is skipped");
            };
            TerminatorEdges::Single(*target)
        } else {
            edges(terminator)
        }
    }

    fn apply_call_return_effect(&mut self, state: &mut Self::Domain, _: BasicBlock, place: &Place) {
        let lookup = self.move_data.rev_lookup.find(place);
        on_lookup_result_bits(self.move_data, lookup, &mut |path| state.kill(path));
    }

    fn get_switch_int_data(
        &mut self,
        block: BasicBlock,
        _: &SwitchTargets,
        _: &Operand,
    ) -> Option<&'a EnumSwitch> {
        self.switches?.get(block)
    }

    fn apply_switch_int_edge_effect(
        &mut self,
        state: &mut Self::Domain,
        data: &mut &'a EnumSwitch,
        target: SwitchTargetIndex,
    ) {
        let inactive = match target {
            SwitchTargetIndex::Normal(index) => InactiveVariants::Active(data.variants[index]),
            SwitchTargetIndex::Otherwise if self.include_inactive_in_otherwise => {
                InactiveVariants::Inactives(&data.variants)
            }
            SwitchTargetIndex::Otherwise => return,
        };
        on_all_inactive_variants(self.move_data, &data.enum_place, &inactive, &mut |path| {
            state.gen_(path)
        });
    }
}

/// Which initializations may have happened: those since a path's local
/// last died.
pub struct EverInitializedPlaces<'a> {
    body: &'a Body,
    move_data: &'a MoveData,
}

impl<'a> EverInitializedPlaces<'a> {
    pub fn new(body: &'a Body, move_data: &'a MoveData) -> Self {
        EverInitializedPlaces { body, move_data }
    }
}

impl Analysis for EverInitializedPlaces<'_> {
    type Domain = DenseBitSet<InitIndex>;
    type SwitchIntData = ();

    fn bottom_value(&self, _: &Body) -> Self::Domain {
        DenseBitSet::new_empty(self.move_data.inits.len())
    }

    // The arguments' initializations come first.
    fn initialize_start_block(&mut self, body: &Body, state: &mut Self::Domain) {
        for arg_init in 0..body.arg_count {
            state.insert(InitIndex::new(arg_init));
        }
    }

    fn apply_primary_statement_effect(
        &mut self,
        state: &mut Self::Domain,
        statement: &Statement,
        location: Location,
    ) {
        let data = self.move_data;
        state.gen_all(data.init_loc_map[location].iter().copied());
        if let StatementKind::StorageDead(local) = statement.kind
            && let Some(path) = data.rev_lookup.find_local(local)
        {
            state.kill_all(data.init_path_map[path.index()].iter().copied());
        }
    }

    fn apply_primary_terminator_effect<'m>(
        &mut self,
        state: &mut Self::Domain,
        terminator: &'m Terminator,
        location: Location,
    ) -> TerminatorEdges<'m> {
        let data = self.move_data;
        state.gen_all(
            (data.init_loc_map[location].iter().copied())
                .filter(|init| data.inits[init.index()].kind != InitKind::NonPanicPathOnly),
        );
        edges(terminator)
    }

    fn apply_call_return_effect(&mut self, state: &mut Self::Domain, block: BasicBlock, _: &Place) {
        let call = self.body.terminator_loc(block);
        state.gen_all(self.move_data.init_loc_map[call].iter().copied());
    }
}
