//! Which move paths may be initialized, and which may not be, at each
//! point of a body: rustc's `MaybeInitializedPlaces` and
//! `MaybeUninitializedPlaces` as drop elaboration configures them,
//! forward gen/kill analyses whose join is union (so the order blocks are
//! visited in does not change the result). Matching on an enum's
//! discriminant tells which variant's fields may be initialized on each
//! edge (rustc's precise enum drop elaboration, on by default).

use bluing_hir::VariantId;
use bluing_ty::layout::POINTER_BITS;
use bluing_ty::ty::{AdtId, TyKind};
use bluing_ty::{ConstEval, TyCx};

use super::move_paths::{InitKind, LookupResult, MoveData, MovePathIndex};
use crate::mir::{
    BasicBlock, Body, BorrowKind, Location, Operand, Place, PlaceElem, Rvalue, StatementKind,
    SwitchTargets, TerminatorKind, UnwindAction,
};

/// The state of a block: a set of move paths, or nothing for a block not
/// reached yet (`MaybeInitializedPlaces`'s `MaybeReachable`).
pub type State = Option<Vec<bool>>;

/// What a move path's initialization does at a point.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropFlagState {
    Present,
    Absent,
}

/// Calls `f` with what `location` does to each move path: a move makes it
/// and all under it absent, so does a drop, and an initialization (not a
/// call's, which counts where it returns) makes them present.
pub fn drop_flag_effects_for_location(
    body: &Body,
    data: &MoveData,
    location: Location,
    f: &mut impl FnMut(MovePathIndex, DropFlagState),
) {
    for &path in data.moves_at(location) {
        data.on_all_children(path, &mut |child| f(child, DropFlagState::Absent));
    }
    let block = body.block(location.block);
    if location.statement_index == block.statements.len()
        && let TerminatorKind::Drop { place, .. } = &block.terminator().kind
        && let LookupResult::Exact(path) = data.find(place)
    {
        data.on_all_children(path, &mut |child| f(child, DropFlagState::Absent));
    }
    for init in data.inits_at(location) {
        if init.kind == InitKind::Deep {
            data.on_all_children(init.path, &mut |child| f(child, DropFlagState::Present));
        }
    }
}

/// Calls `f` with each move path of the arguments, initialized on entry.
pub fn drop_flag_effects_for_function_entry(
    body: &Body,
    data: &MoveData,
    f: &mut impl FnMut(MovePathIndex),
) {
    for arg in 1..=body.arg_count {
        let place = Place::local(crate::mir::Local(arg as u32));
        if let LookupResult::Exact(path) = data.find(&place) {
            data.on_all_children(path, f);
        }
    }
}

/// Which analysis: maybe initialized, or maybe uninitialized.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Inits,
    Uninits,
}

/// Where a `switchInt` on an enum's discriminant goes: the enum and the
/// variant each of its values is.
struct SwitchData {
    enum_place: Place,
    variants: Vec<VariantId>,
}

pub struct Analysis<'a> {
    kind: Kind,
    body: &'a Body,
    data: &'a MoveData,
    /// The `drop`s whose unwind edge is known not to be taken
    /// (uninitialized analysis; the initialized one finds them itself).
    dead_unwinds: Vec<bool>,
}

impl<'a> Analysis<'a> {
    pub fn new(kind: Kind, body: &'a Body, data: &'a MoveData, dead_unwinds: Vec<bool>) -> Self {
        Analysis {
            kind,
            body,
            data,
            dead_unwinds,
        }
    }

    fn paths(&self) -> usize {
        self.data.move_paths.len()
    }

    fn start(&self) -> State {
        let all = self.kind == Kind::Uninits;
        let mut state = vec![all; self.paths()];
        drop_flag_effects_for_function_entry(self.body, self.data, &mut |path| {
            state[path.index()] = !all;
        });
        Some(state)
    }

    fn bottom(&self) -> State {
        match self.kind {
            Kind::Inits => None,
            Kind::Uninits => Some(vec![false; self.paths()]),
        }
    }

    /// Records that `path` is (`Present`) or is not initialized.
    fn update(&self, state: &mut State, path: MovePathIndex, value: DropFlagState) {
        if let Some(state) = state {
            let present = value == DropFlagState::Present;
            state[path.index()] = match self.kind {
                Kind::Inits => present,
                Kind::Uninits => !present,
            };
        }
    }

    /// Makes `path` maybe initialized (`gen` for initialized places, `kill`
    /// for uninitialized ones), whatever the kind.
    fn set(&self, state: &mut State, path: MovePathIndex, value: bool) {
        if let Some(state) = state {
            state[path.index()] = value;
        }
    }

    pub fn statement_effect(&self, state: &mut State, location: Location) {
        drop_flag_effects_for_location(self.body, self.data, location, &mut |path, value| {
            self.update(state, path, value)
        });
        // A mutable borrow may initialize what it borrows.
        if self.kind == Kind::Inits {
            let statement = &self.body.block(location.block).statements[location.statement_index];
            if let StatementKind::Assign(
                _,
                Rvalue::Ref(BorrowKind::Mut { .. }, place) | Rvalue::RawPtr(_, place),
            ) = &statement.kind
                && let LookupResult::Exact(path) = self.data.find(place)
            {
                self.data
                    .on_all_children(path, &mut |child| self.set(state, child, true));
            }
        }
    }

    /// Applies the terminator at `location`; its edges, the unwind edge of
    /// a `drop` known to drop nothing left out.
    pub fn terminator_effect(&self, state: &mut State, location: Location) -> Vec<BasicBlock> {
        let kind = &self.body.block(location.block).terminator().kind;
        let mut edges = kind.successors();
        if let TerminatorKind::Drop {
            target,
            unwind: UnwindAction::Cleanup(_),
            place,
            ..
        } = kind
        {
            let dead = match self.kind {
                Kind::Inits => self.is_unwind_dead(place, state),
                Kind::Uninits => self.dead_unwinds[location.block.index()],
            };
            if dead {
                edges = vec![*target];
            }
        }
        drop_flag_effects_for_location(self.body, self.data, location, &mut |path, value| {
            self.update(state, path, value)
        });
        edges
    }

    /// Whether dropping `place` drops nothing here, so it cannot unwind.
    pub fn is_unwind_dead(&self, place: &Place, state: &State) -> bool {
        let LookupResult::Exact(path) = self.data.find(place) else {
            return false;
        };
        let mut maybe_live = false;
        self.data.on_all_children(path, &mut |child| {
            maybe_live |= state.as_ref().is_some_and(|state| state[child.index()]);
        });
        !maybe_live
    }

    fn call_return_effect(&self, state: &mut State, destination: &Place) {
        if let LookupResult::Exact(path) = self.data.find(destination) {
            self.data.on_all_children(path, &mut |child| {
                self.update(state, child, DropFlagState::Present)
            });
        }
    }

    /// The enum a `switchInt` that ends `block` matches on, and the
    /// variant each of its values is, if the block's last statement read
    /// `discr` from the enum's discriminant.
    fn switch_data(
        &self,
        cx: &mut TyCx<'_>,
        consts: &mut dyn ConstEval,
        block: BasicBlock,
        discr: &Operand,
        targets: &SwitchTargets,
    ) -> Option<SwitchData> {
        let discr = discr.place()?;
        let last = self.body.block(block).statements.last()?;
        let StatementKind::Assign(lhs, Rvalue::Discriminant(enum_place)) = &last.kind else {
            return None;
        };
        if lhs != discr {
            return None;
        }
        let ty = enum_place.ty(&self.body.local_decls, &mut cx.interner).ty;
        let TyKind::Adt(AdtId::Enum(id), _) = *cx.interner.kind(ty) else {
            unreachable!("the discriminant of an enum");
        };
        let all = &cx.hir.enums[id].variants;
        let discriminants = cx.discriminants(consts, id);
        let mut next = 0;
        let mut variants = Vec::new();
        for &(value, _) in &targets.values {
            // The values are in the order of the variants.
            loop {
                if discriminants[next] as u128 & mask(POINTER_BITS) == value {
                    variants.push(all[next]);
                    break;
                }
                next += 1;
            }
        }
        Some(SwitchData {
            enum_place: enum_place.clone(),
            variants,
        })
    }

    /// What going to the target of `switch` that `target` is (`None` for
    /// its otherwise target) says of the enum's variants: the fields of
    /// those it is not are uninitialized.
    fn switch_edge_effect(&self, state: &mut State, switch: &SwitchData, target: Option<usize>) {
        let inactive = |variant: VariantId| match target {
            Some(index) => variant != switch.variants[index],
            None => switch.variants.contains(&variant),
        };
        let LookupResult::Exact(enum_path) = self.data.find(&switch.enum_place) else {
            return;
        };
        for child in self.data.children(enum_path).collect::<Vec<_>>() {
            let place = &self.data.move_paths[child.index()].place;
            let Some(&PlaceElem::Downcast(variant)) = place.projection.last() else {
                unreachable!("an enum's move paths are its variants");
            };
            if inactive(variant) {
                let maybe_init = self.kind == Kind::Uninits;
                self.data
                    .on_all_children(child, &mut |path| self.set(state, path, maybe_init));
            }
        }
    }
}

fn mask(bits: u32) -> u128 {
    if bits == 128 {
        u128::MAX
    } else {
        (1 << bits) - 1
    }
}

/// Adds what `other` has to `state`; whether it changed.
fn join(state: &mut State, other: &State) -> bool {
    match (state.as_mut(), other) {
        (_, None) => false,
        (None, Some(other)) => {
            *state = Some(other.clone());
            true
        }
        (Some(state), Some(other)) => {
            let mut changed = false;
            for (old, &new) in state.iter_mut().zip(other) {
                if new && !*old {
                    *old = true;
                    changed = true;
                }
            }
            changed
        }
    }
}

/// The state on entry to each block, at the fixpoint.
pub fn iterate_to_fixpoint(
    cx: &mut TyCx<'_>,
    consts: &mut dyn ConstEval,
    analysis: &Analysis<'_>,
) -> Vec<State> {
    let body = analysis.body;
    let mut entry = vec![analysis.bottom(); body.basic_blocks.len()];
    entry[0] = analysis.start();
    let mut worklist: std::collections::VecDeque<BasicBlock> = (0..body.basic_blocks.len())
        .map(|b| BasicBlock(b as u32))
        .collect();
    let mut queued = vec![true; body.basic_blocks.len()];
    while let Some(block) = worklist.pop_front() {
        queued[block.index()] = false;
        let mut state = entry[block.index()].clone();
        let data = body.block(block);
        for index in 0..data.statements.len() {
            let location = Location {
                block,
                statement_index: index,
            };
            analysis.statement_effect(&mut state, location);
        }
        let location = Location {
            block,
            statement_index: data.statements.len(),
        };
        let edges = analysis.terminator_effect(&mut state, location);
        let mut propagate = |target: BasicBlock, state: &State| {
            if join(&mut entry[target.index()], state) && !queued[target.index()] {
                queued[target.index()] = true;
                worklist.push_back(target);
            }
        };
        match &data.terminator().kind {
            // The cleanup edge before the call returns, the return edge
            // once its result is there.
            TerminatorKind::Call {
                destination,
                target,
                unwind,
                ..
            } => {
                if let UnwindAction::Cleanup(cleanup) = unwind {
                    propagate(*cleanup, &state);
                }
                if let Some(target) = target {
                    analysis.call_return_effect(&mut state, destination);
                    propagate(*target, &state);
                }
            }
            TerminatorKind::SwitchInt { discr, targets } => {
                match analysis.switch_data(cx, consts, block, discr, targets) {
                    Some(switch) => {
                        for (index, &(_, target)) in targets.values.iter().enumerate() {
                            let mut edge = state.clone();
                            analysis.switch_edge_effect(&mut edge, &switch, Some(index));
                            propagate(target, &edge);
                        }
                        analysis.switch_edge_effect(&mut state, &switch, None);
                        propagate(targets.otherwise, &state);
                    }
                    None => edges
                        .into_iter()
                        .for_each(|target| propagate(target, &state)),
                }
            }
            _ => edges
                .into_iter()
                .for_each(|target| propagate(target, &state)),
        }
    }
    entry
}

/// The state before what is at `location` (rustc's
/// `seek_before_primary_effect`).
pub fn state_before(analysis: &Analysis<'_>, entry: &[State], location: Location) -> State {
    let mut state = entry[location.block.index()].clone();
    for index in 0..location.statement_index {
        let location = Location {
            block: location.block,
            statement_index: index,
        };
        analysis.statement_effect(&mut state, location);
    }
    state
}
