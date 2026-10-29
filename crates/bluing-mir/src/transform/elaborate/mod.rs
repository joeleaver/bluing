//! Drop elaboration, as rustc's `ElaborateDrops`: MIR building puts a
//! `drop` wherever a value may go out of scope, whether or not it is
//! still there; this pass, from which move paths are initialized where
//! (`move_paths`, `inits`), removes the drops of what is surely gone,
//! keeps those of what is surely there, and for what may or may not be
//! adds a boolean drop flag, set where the value is initialized and
//! cleared where it moves out, that the drop tests (`drop`, which also
//! drops the fields still there of a value partly moved out of).

mod drop;

use bluing_base::TextRange;
use bluing_ty::{ConstEval, TyCx};
use bluing_typeck::BodyEnv;

use self::drop::{DropFlagMode, DropStyle, Unwind, elaborate_drop};
use crate::dataflow::drop_flag_effects::{
    DropFlagState, EnumSwitches, drop_flag_effects_for_function_entry,
    drop_flag_effects_for_location, move_path_children_matching, on_all_children_bits,
};
use crate::dataflow::impls::{MaybeInitializedPlaces, MaybeUninitializedPlaces};
use crate::dataflow::move_paths::{LookupResult, MoveData, MovePathIndex};
use crate::dataflow::{Analysis, DenseBitSet, ResultsCursor};
use crate::mir::{
    BasicBlock, Body, Constant, ConstantValue, Local, Location, Operand, Place, PlaceElem, Rvalue,
    TerminatorKind, UnwindAction, WithRetag,
};
use crate::transform::patch::MirPatch;

pub fn elaborate_drops(
    cx: &mut TyCx<'_>,
    consts: &mut dyn ConstEval,
    env: &mut BodyEnv,
    body: &mut Body,
) {
    let data = MoveData::gather_moves(cx, body, &mut |cx, ty| env.needs_drop(cx, consts, ty));
    let switches = EnumSwitches::compute(cx, consts, body);
    let patch = {
        let body = &*body;
        let mut inits = ResultsCursor::new(
            body,
            MaybeInitializedPlaces::new(body, &data, &switches)
                .exclude_inactive_in_otherwise()
                .skipping_unreachable_unwind()
                .iterate_to_fixpoint(body),
        );
        let dead_unwinds = compute_dead_unwinds(body, &mut inits);
        let uninits = ResultsCursor::new(
            body,
            MaybeUninitializedPlaces::new(body, &data)
                .include_inactive_in_otherwise()
                .mark_inactive_variants_as_uninit(&switches)
                .skipping_unreachable_unwind(dead_unwinds)
                .iterate_to_fixpoint(body),
        );
        let mut elaborator = Elaborator {
            cx,
            consts,
            env,
            body,
            data: &data,
            inits,
            uninits,
            drop_flags: vec![None; data.move_paths.len()],
            patch: MirPatch::new(body),
        };
        elaborator.elaborate();
        elaborator.patch
    };
    patch.apply(body);
}

/// The `drop`s that unwind to a cleanup block but drop nothing, so cannot
/// unwind.
fn compute_dead_unwinds(
    body: &Body,
    inits: &mut ResultsCursor<'_, MaybeInitializedPlaces<'_>>,
) -> DenseBitSet<BasicBlock> {
    let mut dead = DenseBitSet::new_empty(body.basic_blocks.len());
    for (index, block) in body.basic_blocks.iter().enumerate() {
        let TerminatorKind::Drop {
            place,
            unwind: UnwindAction::Cleanup(_),
            ..
        } = &block.terminator().kind
        else {
            continue;
        };
        let block = BasicBlock(index as u32);
        inits.seek_before_primary_effect(body.terminator_loc(block));
        if inits.analysis().is_unwind_dead(place, inits.get()) {
            dead.insert(block);
        }
    }
    dead
}

pub(super) struct Elaborator<'e, 'cx> {
    pub cx: &'e mut TyCx<'cx>,
    pub consts: &'e mut dyn ConstEval,
    pub env: &'e mut BodyEnv,
    pub body: &'e Body,
    pub data: &'e MoveData,
    /// Where the drop being elaborated is, once `seek_before` went there.
    inits: ResultsCursor<'e, MaybeInitializedPlaces<'e>>,
    uninits: ResultsCursor<'e, MaybeUninitializedPlaces<'e>>,
    /// The drop flag of each move path that has one.
    drop_flags: Vec<Option<Local>>,
    pub patch: MirPatch,
}

impl Elaborator<'_, '_> {
    fn seek_before(&mut self, location: Location) {
        self.inits.seek_before_primary_effect(location);
        self.uninits.seek_before_primary_effect(location);
    }

    fn maybe_init_uninit(&self, path: MovePathIndex) -> (bool, bool) {
        (
            self.inits.get().contains(path),
            self.uninits.get().contains(path),
        )
    }

    /// How a drop of `path` (with what is under it, if `Deep`) must be
    /// done where the drop being elaborated is.
    pub fn drop_style(&self, path: MovePathIndex, mode: DropFlagMode) -> DropStyle {
        let ((maybe_init, maybe_uninit), multipart) = match mode {
            DropFlagMode::Shallow => (self.maybe_init_uninit(path), false),
            DropFlagMode::Deep => {
                let (mut some_init, mut some_uninit, mut count) = (false, false, 0);
                on_all_children_bits(self.data, path, &mut |child| {
                    let (init, uninit) = self.maybe_init_uninit(child);
                    some_init |= init;
                    some_uninit |= uninit;
                    count += 1;
                });
                ((some_init, some_uninit), count != 1)
            }
        };
        match (maybe_init, maybe_uninit, multipart) {
            (false, _, _) => DropStyle::Dead,
            (true, false, _) => DropStyle::Static,
            (true, true, false) => DropStyle::Conditional,
            (true, true, true) => DropStyle::Open,
        }
    }

    pub fn clear_drop_flag(&mut self, location: Location, path: MovePathIndex, mode: DropFlagMode) {
        match mode {
            DropFlagMode::Shallow => self.set_drop_flag(location, path, DropFlagState::Absent),
            DropFlagMode::Deep => {
                let mut paths = Vec::new();
                on_all_children_bits(self.data, path, &mut |child| paths.push(child));
                for child in paths {
                    self.set_drop_flag(location, child, DropFlagState::Absent);
                }
            }
        }
    }

    pub fn field_subpath(&self, path: MovePathIndex, field: usize) -> Option<MovePathIndex> {
        move_path_children_matching(
            self.data,
            path,
            |elem| matches!(*elem, PlaceElem::Field(index, _) if index == field),
        )
    }

    pub fn array_subpath(&self, path: MovePathIndex, index: u64) -> Option<MovePathIndex> {
        move_path_children_matching(
            self.data,
            path,
            |elem| matches!(*elem, PlaceElem::ConstantIndex { offset, .. } if offset == index),
        )
    }

    pub fn downcast_subpath(
        &self,
        path: MovePathIndex,
        variant: bluing_hir::VariantId,
    ) -> Option<MovePathIndex> {
        move_path_children_matching(self.data, path, |elem| {
            *elem == PlaceElem::Downcast(variant)
        })
    }

    pub fn get_drop_flag(&self, path: MovePathIndex) -> Option<Operand> {
        self.drop_flags[path.index()].map(|flag| Operand::Copy(Place::local(flag)))
    }

    fn create_drop_flag(&mut self, path: MovePathIndex, range: TextRange) {
        if self.drop_flags[path.index()].is_none() {
            let bool = self.cx.interner.intern(bluing_ty::ty::TyKind::Bool);
            self.drop_flags[path.index()] = Some(self.patch.new_temp(bool, range));
        }
    }

    fn constant_bool(&mut self, value: bool) -> Rvalue {
        let bool = self.cx.interner.intern(bluing_ty::ty::TyKind::Bool);
        Rvalue::Use(
            Operand::Constant(Box::new(Constant {
                ty: bool,
                value: ConstantValue::Scalar(u128::from(value)),
            })),
            WithRetag::Yes,
        )
    }

    fn set_drop_flag(&mut self, location: Location, path: MovePathIndex, value: DropFlagState) {
        if let Some(flag) = self.drop_flags[path.index()] {
            let rvalue = self.constant_bool(value == DropFlagState::Present);
            self.patch.add_assign(location, Place::local(flag), rvalue);
        }
    }

    fn elaborate(&mut self) {
        self.collect_drop_flags();
        self.elaborate_drops();
        self.drop_flags_on_init();
        self.drop_flags_for_fn_rets();
        self.drop_flags_for_args();
        self.drop_flags_for_locs();
    }

    /// A drop flag for each path a drop may or may not find initialized.
    fn collect_drop_flags(&mut self) {
        let body = self.body;
        for (index, block) in body.basic_blocks.iter().enumerate() {
            let terminator = block.terminator();
            let TerminatorKind::Drop { place, .. } = &terminator.kind else {
                continue;
            };
            let LookupResult::Exact(path) = self.data.rev_lookup.find(place) else {
                continue;
            };
            self.seek_before(body.terminator_loc(BasicBlock(index as u32)));
            let mut flagged = Vec::new();
            on_all_children_bits(self.data, path, &mut |child| {
                if let (true, true) = self.maybe_init_uninit(child) {
                    flagged.push(child);
                }
            });
            for child in flagged {
                self.create_drop_flag(child, terminator.source_info.range);
            }
        }
    }

    fn elaborate_drops(&mut self) {
        let body = self.body;
        for (index, block) in body.basic_blocks.iter().enumerate() {
            let block_id = BasicBlock(index as u32);
            let terminator = block.terminator();
            let TerminatorKind::Drop {
                place,
                target,
                unwind,
                ..
            } = &terminator.kind
            else {
                continue;
            };
            // A drop of what needs none has no move path; it goes.
            let ty = place.ty(&body.local_decls, &mut self.cx.interner).ty;
            if !self.env.needs_drop(self.cx, self.consts, ty) {
                self.patch
                    .patch_terminator(block_id, TerminatorKind::Goto { target: *target });
                continue;
            }
            // A drop of what has no move path (behind a reference, after
            // being replaced) stays.
            let LookupResult::Exact(path) = self.data.rev_lookup.find(place) else {
                continue;
            };
            let unwind = match unwind {
                _ if block.is_cleanup => Unwind::InCleanup,
                UnwindAction::Cleanup(cleanup) => Unwind::To(*cleanup),
                UnwindAction::Continue => Unwind::To(self.patch.resume_block()),
                UnwindAction::Unreachable => Unwind::To(self.patch.unreachable_cleanup_block()),
                UnwindAction::Terminate => unreachable!("only a cleanup block terminates"),
            };
            self.seek_before(body.terminator_loc(block_id));
            elaborate_drop(
                self,
                terminator.source_info,
                place.clone(),
                path,
                *target,
                unwind,
                block_id,
            );
        }
    }

    /// Every drop flag starts cleared.
    fn drop_flags_on_init(&mut self) {
        let start = Location {
            block: BasicBlock(0),
            statement_index: 0,
        };
        for flag in self.drop_flags.clone().into_iter().flatten() {
            let rvalue = self.constant_bool(false);
            self.patch.add_assign(start, Place::local(flag), rvalue);
        }
    }

    /// A call's result is initialized where the call returns, if it may
    /// unwind (its return edge is not critical then).
    fn drop_flags_for_fn_rets(&mut self) {
        let body = self.body;
        for block in &body.basic_blocks {
            if let TerminatorKind::Call {
                destination,
                target: Some(target),
                unwind: UnwindAction::Cleanup(_),
                ..
            } = &block.terminator().kind
            {
                let location = Location {
                    block: *target,
                    statement_index: 0,
                };
                self.set_flags_of(location, destination, DropFlagState::Present);
            }
        }
    }

    fn drop_flags_for_args(&mut self) {
        let start = Location {
            block: BasicBlock(0),
            statement_index: 0,
        };
        let mut paths = Vec::new();
        drop_flag_effects_for_function_entry(self.body, self.data, &mut |path, _| paths.push(path));
        for path in paths {
            self.set_drop_flag(start, path, DropFlagState::Present);
        }
    }

    /// The flags each statement and terminator of the body (not the blocks
    /// elaboration made, which set their own) sets and clears.
    fn drop_flags_for_locs(&mut self) {
        let body = self.body;
        for (index, block) in body.basic_blocks.iter().enumerate() {
            let block_id = BasicBlock(index as u32);
            for statement_index in 0..=block.statements.len() {
                if statement_index == block.statements.len()
                    && let TerminatorKind::Drop { .. } = block.terminator().kind
                {
                    continue;
                }
                let location = Location {
                    block: block_id,
                    statement_index,
                };
                let mut effects = Vec::new();
                drop_flag_effects_for_location(body, self.data, location, &mut |p, s| {
                    effects.push((p, s))
                });
                for (path, state) in effects {
                    self.set_drop_flag(location, path, state);
                }
            }
            // A call that cannot unwind may return over a critical edge,
            // so its result counts as initialized before it.
            if let TerminatorKind::Call {
                destination,
                target: Some(_),
                unwind: UnwindAction::Continue | UnwindAction::Unreachable | UnwindAction::Terminate,
                ..
            } = &block.terminator().kind
            {
                let location = body.terminator_loc(block_id);
                self.set_flags_of(location, destination, DropFlagState::Present);
            }
        }
    }

    fn set_flags_of(&mut self, location: Location, place: &Place, state: DropFlagState) {
        if let LookupResult::Exact(path) = self.data.rev_lookup.find(place) {
            let mut paths = Vec::new();
            on_all_children_bits(self.data, path, &mut |child| paths.push(child));
            for child in paths {
                self.set_drop_flag(location, child, state);
            }
        }
    }
}
