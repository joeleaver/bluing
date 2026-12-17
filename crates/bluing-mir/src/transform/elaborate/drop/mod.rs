//! Elaborating one drop, as rustc's `elaborate_drop.rs`: a drop of what is
//! surely gone goes, one of what is surely there stays, one of what may
//! be tests the drop flag, and one of what was partly moved out of is
//! "open": its fields (a struct's or tuple's, the active variant's of an
//! enum, an array's elements) are each dropped as they need, in a ladder
//! of blocks with a twin ladder for unwinding (`adt`, `array`). Bluing's
//! types have no destructors of their own and no `Box`, so only these
//! shapes arise.

mod adt;
mod array;

use bluing_hir::resolve::FieldOwner;
use bluing_ty::ty::{Const, Substs, Ty, TyKind, UintTy};

use super::Elaborator;
use crate::dataflow::move_paths::MovePathIndex;
use crate::mir::{
    BasicBlock, BasicBlockData, Constant, ConstantValue, Local, Location, Operand, Place,
    PlaceElem, Rvalue, SourceInfo, Statement, StatementKind, SwitchTargets, Terminator,
    TerminatorKind,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropStyle {
    Dead,
    Static,
    Conditional,
    Open,
}

#[derive(Clone, Copy, Debug)]
pub enum DropFlagMode {
    Shallow,
    Deep,
}

/// Where a drop unwinds to: a block, or nowhere, being on a cleanup path.
#[derive(Clone, Copy, Debug)]
pub enum Unwind {
    To(BasicBlock),
    InCleanup,
}

impl Unwind {
    fn is_cleanup(self) -> bool {
        matches!(self, Unwind::InCleanup)
    }

    fn into_action(self) -> crate::mir::UnwindAction {
        match self {
            Unwind::To(block) => crate::mir::UnwindAction::Cleanup(block),
            Unwind::InCleanup => crate::mir::UnwindAction::Terminate,
        }
    }

    fn map(self, f: impl FnOnce(BasicBlock) -> BasicBlock) -> Unwind {
        match self {
            Unwind::To(block) => Unwind::To(f(block)),
            Unwind::InCleanup => Unwind::InCleanup,
        }
    }
}

struct DropCtxt<'a, 'e, 'cx> {
    elaborator: &'a mut Elaborator<'e, 'cx>,
    source_info: SourceInfo,
    place: Place,
    path: MovePathIndex,
    succ: BasicBlock,
    unwind: Unwind,
}

/// Elaborates the drop of `place` (move path `path`) that ends `block`.
pub fn elaborate_drop(
    elaborator: &mut Elaborator<'_, '_>,
    source_info: SourceInfo,
    place: Place,
    path: MovePathIndex,
    succ: BasicBlock,
    unwind: Unwind,
    block: BasicBlock,
) {
    DropCtxt {
        elaborator,
        source_info,
        place,
        path,
        succ,
        unwind,
    }
    .elaborate_drop(block)
}

impl DropCtxt<'_, '_, '_> {
    fn place_ty(&mut self, place: &Place) -> Ty {
        let e = &mut *self.elaborator;
        if place.local.index() < e.body.local_decls.len() {
            place.ty(&e.body.local_decls, &mut e.cx.interner).ty
        } else {
            let start = crate::mir::PlaceTy::from_ty(e.patch.local_ty(place.local));
            (place.projection.iter())
                .fold(start, |ty, elem| ty.projection_ty(elem, &mut e.cx.interner))
                .ty
        }
    }

    fn needs_drop(&mut self, ty: Ty) -> bool {
        self.elaborator
            .env
            .needs_drop(self.elaborator.cx, self.elaborator.consts, ty)
    }

    fn elaborate_drop(&mut self, block: BasicBlock) {
        let kind = match self.elaborator.drop_style(self.path, DropFlagMode::Deep) {
            DropStyle::Dead => TerminatorKind::Goto { target: self.succ },
            DropStyle::Static => TerminatorKind::Drop {
                place: self.place.clone(),
                target: self.succ,
                unwind: self.unwind.into_action(),
                replace: false,
            },
            DropStyle::Conditional => {
                let target = self.complete_drop(self.succ, self.unwind);
                TerminatorKind::Goto { target }
            }
            DropStyle::Open => {
                let target = self.open_drop();
                TerminatorKind::Goto { target }
            }
        };
        self.elaborator.patch.patch_terminator(block, kind);
    }

    /// Each field of `variant_path`'s variant (`owner`, with `substs`)
    /// at `base`, with its move path if it has one.
    fn move_paths_for_fields(
        &mut self,
        base: &Place,
        variant_path: MovePathIndex,
        owner: FieldOwner,
        substs: Substs,
    ) -> Vec<(Place, Option<MovePathIndex>)> {
        let count = bluing_typeck::field_count(self.elaborator.cx.hir, owner);
        (0..count)
            .map(|index| {
                let subpath = self.elaborator.field_subpath(variant_path, index);
                let e = &mut *self.elaborator;
                let ty = e.env.field_ty(e.cx, e.consts, owner, index, substs);
                (base.project(PlaceElem::Field(index, ty)), subpath)
            })
            .collect()
    }

    fn drop_subpath(
        &mut self,
        place: Place,
        path: Option<MovePathIndex>,
        succ: BasicBlock,
        unwind: Unwind,
    ) -> BasicBlock {
        match path {
            Some(path) => DropCtxt {
                elaborator: self.elaborator,
                source_info: self.source_info,
                place,
                path,
                succ,
                unwind,
            }
            .elaborated_drop_block(),
            // A field with no move path of its own goes with the whole.
            None => DropCtxt {
                elaborator: self.elaborator,
                source_info: self.source_info,
                place,
                path: self.path,
                succ,
                unwind,
            }
            .complete_drop(succ, unwind),
        }
    }

    /// Half a drop ladder: the blocks dropping the last 0, 1, ... fields,
    /// each unwinding to the matching step of `unwind_ladder`.
    fn drop_halfladder(
        &mut self,
        unwind_ladder: &[Unwind],
        mut succ: BasicBlock,
        fields: &[(Place, Option<MovePathIndex>)],
    ) -> Vec<BasicBlock> {
        let mut ladder = vec![succ];
        for ((place, path), &unwind) in fields.iter().rev().zip(unwind_ladder) {
            succ = self.drop_subpath(place.clone(), *path, succ, unwind);
            ladder.push(succ);
        }
        ladder
    }

    /// Where a ladder ends: the whole's flag cleared, then `succ`.
    fn drop_ladder_bottom(&mut self) -> (BasicBlock, Unwind) {
        let succ = self.drop_flag_reset_block(DropFlagMode::Shallow, self.succ, self.unwind);
        (succ, self.unwind)
    }

    /// The ladder dropping `fields` (those that need it), then `succ`;
    /// its first block, and where its unwinding starts.
    fn drop_ladder(
        &mut self,
        mut fields: Vec<(Place, Option<MovePathIndex>)>,
        succ: BasicBlock,
        unwind: Unwind,
    ) -> (BasicBlock, Unwind) {
        fields.retain(|(place, _)| {
            let ty = self.place_ty(place);
            self.needs_drop(ty)
        });
        let in_cleanup = vec![Unwind::InCleanup; fields.len() + 1];
        let unwind_ladder: Vec<Unwind> = match unwind {
            Unwind::To(succ) => (self.drop_halfladder(&in_cleanup, succ, &fields).into_iter())
                .map(Unwind::To)
                .collect(),
            Unwind::InCleanup => in_cleanup,
        };
        let normal_ladder = self.drop_halfladder(&unwind_ladder, succ, &fields);
        (
            *normal_ladder.last().expect("a ladder"),
            *unwind_ladder.last().expect("a ladder"),
        )
    }

    /// The drop of a value partly moved out of: of what is still there.
    fn open_drop(&mut self) -> BasicBlock {
        let ty = self.place_ty(&self.place.clone());
        match self.elaborator.cx.interner.kind(ty).clone() {
            TyKind::Tuple(list) => {
                let tys = self.elaborator.cx.interner.tys(list).to_vec();
                self.open_drop_for_tuple(&tys)
            }
            TyKind::Adt(adt, substs) => self.open_drop_for_adt(adt, substs),
            TyKind::Array(element, len) => {
                let size = match len {
                    Const::Value(len) => Some(len as u64),
                    _ => None,
                };
                self.open_drop_for_array(ty, element, size)
            }
            TyKind::Slice(element) => self.drop_loop_trio_for_slice(element),
            other => unreachable!("an open drop of {other:?}"),
        }
    }

    fn complete_drop(&mut self, succ: BasicBlock, unwind: Unwind) -> BasicBlock {
        let drop_block = self.drop_block(succ, unwind);
        self.drop_flag_test_block(drop_block, succ, unwind)
    }

    /// A block clearing the drop flag (and those under it, if `Deep`),
    /// then going to `succ`; on a cleanup path, where the flag is not read
    /// again, `succ` itself.
    fn drop_flag_reset_block(
        &mut self,
        mode: DropFlagMode,
        succ: BasicBlock,
        unwind: Unwind,
    ) -> BasicBlock {
        if unwind.is_cleanup() {
            return succ;
        }
        let block = self.new_block(unwind, TerminatorKind::Goto { target: succ });
        let start = Location {
            block,
            statement_index: 0,
        };
        self.elaborator.clear_drop_flag(start, self.path, mode);
        block
    }

    fn elaborated_drop_block(&mut self) -> BasicBlock {
        let block = self.new_block(
            self.unwind,
            TerminatorKind::Drop {
                place: self.place.clone(),
                target: self.succ,
                unwind: self.unwind.into_action(),
                replace: false,
            },
        );
        self.elaborate_drop(block);
        block
    }

    fn drop_block(&mut self, target: BasicBlock, unwind: Unwind) -> BasicBlock {
        let kind = TerminatorKind::Drop {
            place: self.place.clone(),
            target,
            unwind: unwind.into_action(),
            replace: false,
        };
        self.new_block(unwind, kind)
    }

    fn goto_block(&mut self, target: BasicBlock, unwind: Unwind) -> BasicBlock {
        self.new_block(unwind, TerminatorKind::Goto { target })
    }

    /// The block testing the drop flag, to `on_set` or `on_unset`; either
    /// of them where the flag's value is known.
    fn drop_flag_test_block(
        &mut self,
        on_set: BasicBlock,
        on_unset: BasicBlock,
        unwind: Unwind,
    ) -> BasicBlock {
        match self.elaborator.drop_style(self.path, DropFlagMode::Shallow) {
            DropStyle::Dead => on_unset,
            DropStyle::Static => on_set,
            DropStyle::Conditional | DropStyle::Open => {
                let flag = self
                    .elaborator
                    .get_drop_flag(self.path)
                    .expect("a drop flag");
                let kind = TerminatorKind::SwitchInt {
                    discr: flag,
                    targets: SwitchTargets::if_(on_set, on_unset),
                };
                self.new_block(unwind, kind)
            }
        }
    }

    fn new_block(&mut self, unwind: Unwind, kind: TerminatorKind) -> BasicBlock {
        self.new_block_with_statements(unwind, Vec::new(), kind)
    }

    fn new_block_with_statements(
        &mut self,
        unwind: Unwind,
        statements: Vec<Statement>,
        kind: TerminatorKind,
    ) -> BasicBlock {
        self.elaborator.patch.new_block(BasicBlockData {
            statements,
            terminator: Some(Terminator {
                source_info: self.source_info,
                kind,
            }),
            is_cleanup: unwind.is_cleanup(),
        })
    }

    fn new_temp(&mut self, ty: Ty) -> Local {
        self.elaborator.patch.new_temp(ty, self.source_info.range)
    }

    fn constant_usize(&mut self, value: u128) -> Operand {
        let usize = self
            .elaborator
            .cx
            .interner
            .intern(TyKind::Uint(UintTy::Usize));
        Operand::Constant(Box::new(Constant {
            ty: usize,
            value: ConstantValue::Scalar(value),
        }))
    }

    fn assign(&self, place: Place, rvalue: Rvalue) -> Statement {
        Statement {
            source_info: self.source_info,
            kind: StatementKind::Assign(place, rvalue),
        }
    }
}
