//! Reporting a use of what may be uninitialized, as rustc's
//! `report_use_of_moved_or_uninitialized`: if a move out of the path (or
//! a path it is in) reaches the use, the use of a moved value (E0382),
//! reported once for the same moves; otherwise a use of an uninitialized
//! binding (E0381), once per local.

use rustc_hash::FxHashSet;

use bluing_base::{Code, Diagnostic, TextRange};

use super::diagnostics::DescribePlaceOpt;
use super::{InitializationRequiringAction, MirBorrowckCtxt};

/// How rustc describes the place moved out of or uninitialized.
const MOVED_PLACE: DescribePlaceOpt = DescribePlaceOpt {
    including_downcast: true,
    including_tuple_field: true,
};
use crate::dataflow::move_paths::{MoveOutIndex, MovePathIndex};
use crate::graph::ControlFlowGraph;
use crate::mir::{Location, Place, StatementKind};

impl MirBorrowckCtxt<'_, '_> {
    pub(super) fn report_use_of_moved_or_uninitialized(
        &mut self,
        location: Location,
        action: InitializationRequiringAction,
        (moved_place, used_place, range): (&Place, &Place, TextRange),
        mpi: MovePathIndex,
    ) {
        let move_out_indices = self.get_moved_indexes(location, mpi);
        if move_out_indices.is_empty() {
            if !self.uninitialized_error_reported.insert(used_place.local) {
                return;
            }
            let diagnostic = self.report_use_of_uninitialized(mpi, moved_place, action, range);
            self.diags.buffer_error(diagnostic);
        } else {
            if let Some(reported_place) = self.diags.has_move_error(&move_out_indices)
                && is_prefix_of(used_place, reported_place)
            {
                return;
            }
            let is_partial_move = move_out_indices.iter().any(|moi| {
                let move_out = self.move_data.moves[moi.index()];
                let moved = &self.move_data.move_paths[move_out.path.index()].place;
                used_place != moved && is_prefix_of(used_place, moved)
            });
            let partially = if is_partial_move { "partially " } else { "" };
            let moved_path = (self.describe_place_with_options(moved_place, MOVED_PLACE))
                .map(|path| format!(": `{path}`"))
                .unwrap_or_default();
            let message = format!("{} of {partially}moved value{moved_path}", action.as_noun());
            let diagnostic = Diagnostic::new(self.file, range, Code::Moved, message);
            self.diags
                .buffer_move_error(move_out_indices, used_place.clone(), diagnostic);
        }
    }

    /// The error for a use of what was never initialized, or not on every
    /// path. rustc words it "is possibly-uninitialized" when the place is
    /// initialized somewhere but not around the use.
    fn report_use_of_uninitialized(
        &mut self,
        mpi: MovePathIndex,
        moved_place: &Place,
        action: InitializationRequiringAction,
        range: TextRange,
    ) -> Diagnostic {
        let spans: Vec<TextRange> = (self.move_data.init_path_map[mpi.index()].iter())
            .map(|&init| self.move_data.inits[init.index()].range(self.body))
            .collect();
        let desc = (self.describe_place_with_options(moved_place, MOVED_PLACE))
            .map(|name| format!("`{name}` "))
            .unwrap_or_default();
        let isnt_initialized = match action {
            InitializationRequiringAction::PartialAssignment => "isn't fully initialized",
            _ if !spans.iter().any(|init| !init.contains_range(range)) => "isn't initialized",
            _ => "is possibly-uninitialized",
        };
        let used = action.as_general_verb_in_past_tense();
        Diagnostic::new(
            self.file,
            range,
            Code::Uninitialized,
            format!("{used} binding {desc}{isnt_initialized}"),
        )
    }

    /// The moves out of `mpi` or a path it is in that reach `location`,
    /// found by searching back from it: each search stops at a move or an
    /// initialization; moves around a loop count only when the path is
    /// initialized on entry to it.
    fn get_moved_indexes(&self, location: Location, mpi: MovePathIndex) -> Vec<MoveOutIndex> {
        let mut mpis = vec![mpi];
        mpis.extend(self.move_data.parents(mpi));
        let mut stack = Vec::new();
        let mut back_edge_stack = Vec::new();
        for predecessor in self.predecessor_locations(location) {
            if self.location_dominates(location, predecessor) {
                back_edge_stack.push(predecessor);
            } else {
                stack.push(predecessor);
            }
        }
        let mut reached_start = false;
        // Whether the path is an argument's, initialized on entry.
        let is_argument = (1..=self.body.arg_count).any(|arg| {
            (self.move_data.rev_lookup)
                .find_local(crate::mir::Local(arg as u32))
                .is_some_and(|path| mpis.contains(&path))
        });
        let mut visited = FxHashSet::default();
        let mut result = Vec::new();
        // Whether the search stops at `location`.
        let mut dfs_iter = |result: &mut Vec<MoveOutIndex>, location: Location| {
            if !visited.insert(location) {
                return true;
            }
            // Only the moves the code writes count, not those of a
            // `StorageDead`.
            let statement = self
                .body
                .block(location.block)
                .statements
                .get(location.statement_index);
            if !matches!(
                statement.map(|s| &s.kind),
                Some(StatementKind::StorageDead(_))
            ) {
                // A move of `a.b` or `a` is also one of `a.b.c`.
                for &moi in &self.move_data.loc_map[location] {
                    let path = self.move_data.moves[moi.index()].path;
                    if mpis.contains(&path) {
                        result.push(moi);
                        // Earlier moves would only confuse: the error
                        // they cause is reported where they reach.
                        return true;
                    }
                }
            }
            // An initialization ends the search.
            (self.move_data.init_loc_map[location].iter()).any(|&init| {
                let init = self.move_data.inits[init.index()];
                mpis.contains(&init.path)
            })
        };
        while let Some(location) = stack.pop() {
            if dfs_iter(&mut result, location) {
                continue;
            }
            let mut has_predecessor = false;
            for predecessor in self.predecessor_locations(location) {
                if self.location_dominates(location, predecessor) {
                    back_edge_stack.push(predecessor);
                } else {
                    stack.push(predecessor);
                }
                has_predecessor = true;
            }
            if !has_predecessor {
                reached_start = true;
            }
        }
        // Moves in later iterations of a loop count only if the path is
        // surely initialized on entry to the loop: if a path back to the
        // start has no move or initialization, it may not be.
        if (is_argument || !reached_start) && result.is_empty() {
            while let Some(location) = back_edge_stack.pop() {
                if dfs_iter(&mut result, location) {
                    continue;
                }
                back_edge_stack.extend(self.predecessor_locations(location));
            }
        }
        result
    }

    /// The locations right before `location`: the statement before it,
    /// or the terminators of its block's predecessors.
    fn predecessor_locations(&self, location: Location) -> Vec<Location> {
        if location.statement_index == 0 {
            (self.graph.predecessors(location.block))
                .map(|block| self.body.terminator_loc(block))
                .collect()
        } else {
            vec![Location {
                statement_index: location.statement_index - 1,
                ..location
            }]
        }
    }

    /// Whether every path from the start to `b` goes through `a`.
    fn location_dominates(&self, a: Location, b: Location) -> bool {
        if a.block == b.block {
            a.statement_index <= b.statement_index
        } else {
            self.dominators.dominates(a.block, b.block)
        }
    }
}

/// Whether `place` is `other` or a place `other` projects from.
pub(super) fn is_prefix_of(place: &Place, other: &Place) -> bool {
    place.local == other.local
        && place.projection.len() <= other.projection.len()
        && place.projection[..] == other.projection[..place.projection.len()]
}
