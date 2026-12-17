//! Open drops of arrays: of the elements moved out of by constant index
//! as they need and the rest by ranges, or of every element by a loop over
//! the array as a slice (where its length is not known).

use bluing_ty::ty::{Mutability, Ty, TyKind, UintTy};

use super::{DropCtxt, DropFlagMode, Unwind};
use crate::dataflow::move_paths::MovePathIndex;
use crate::mir::{
    BasicBlock, BinOp, CastKind, CoercionSource, Local, Operand, Place, PlaceElem, PointerCoercion,
    RawPtrKind, Rvalue, SwitchTargets, TerminatorKind, UnOp, WithRetag,
};

impl DropCtxt<'_, '_, '_> {
    /// The loop dropping the elements of the slice `self.place` points to,
    /// from `cur` to `len`.
    fn drop_loop(
        &mut self,
        succ: BasicBlock,
        cur: Local,
        len: Local,
        element: Ty,
        unwind: Unwind,
    ) -> BasicBlock {
        let interner = &mut self.elaborator.cx.interner;
        let ptr_ty = interner.intern(TyKind::RawPtr(element, Mutability::Mut));
        let bool = interner.intern(TyKind::Bool);
        let ptr = Place::local(self.new_temp(ptr_ty));
        let can_go = Place::local(self.new_temp(bool));
        let one = self.constant_usize(1);
        let statements = vec![
            self.assign(
                ptr.clone(),
                Rvalue::RawPtr(RawPtrKind::Mut, self.place.project(PlaceElem::Index(cur))),
            ),
            self.assign(
                Place::local(cur),
                Rvalue::BinaryOp(
                    BinOp::Add,
                    Box::new((Operand::Move(Place::local(cur)), one)),
                ),
            ),
        ];
        // Its terminator is the drop, made once the loop's head is.
        let drop_block =
            self.new_block_with_statements(unwind, statements, TerminatorKind::Unreachable);
        let compare = self.assign(
            can_go.clone(),
            Rvalue::BinaryOp(
                BinOp::Eq,
                Box::new((
                    Operand::Copy(Place::local(cur)),
                    Operand::Copy(Place::local(len)),
                )),
            ),
        );
        let loop_block = self.new_block_with_statements(
            unwind,
            vec![compare],
            TerminatorKind::SwitchInt {
                discr: Operand::Move(can_go),
                targets: SwitchTargets::if_(succ, drop_block),
            },
        );
        self.elaborator.patch.patch_terminator(
            drop_block,
            TerminatorKind::Drop {
                place: ptr.project(PlaceElem::Deref),
                target: loop_block,
                unwind: unwind.into_action(),
                replace: false,
            },
        );
        loop_block
    }

    /// Drops what is left of an array partly moved out of: the elements
    /// moved out of by constant index are dropped as they need, the rest
    /// in ranges; or, when none was, every element through a slice.
    pub(super) fn open_drop_for_array(
        &mut self,
        array_ty: Ty,
        element: Ty,
        size: Option<u64>,
    ) -> BasicBlock {
        enum Projection {
            Drop(std::ops::Range<u64>),
            Keep(u64, MovePathIndex),
        }
        if let Some(size) = size {
            let mut ranges = Vec::new();
            let mut dropping = true;
            let mut start = 0;
            for index in 0..size {
                let path = self.elaborator.array_subpath(self.path, index);
                if dropping && path.is_some() {
                    ranges.push(Projection::Drop(start..index));
                    dropping = false;
                } else if !dropping && path.is_none() {
                    dropping = true;
                    start = index;
                }
                if let Some(path) = path {
                    ranges.push(Projection::Keep(index, path));
                }
            }
            if !ranges.is_empty() {
                if dropping {
                    ranges.push(Projection::Drop(start..size));
                }
                let fields = (ranges.iter().rev())
                    .map(|projection| match *projection {
                        Projection::Drop(ref range) => (
                            self.place.project(PlaceElem::Subslice {
                                from: range.start,
                                to: range.end,
                                from_end: false,
                            }),
                            None,
                        ),
                        Projection::Keep(offset, path) => (
                            self.place.project(PlaceElem::ConstantIndex {
                                offset,
                                min_length: size,
                                from_end: false,
                            }),
                            Some(path),
                        ),
                    })
                    .collect();
                let (succ, unwind) = self.drop_ladder_bottom();
                return self.drop_ladder(fields, succ, unwind).0;
            }
        }
        let interner = &mut self.elaborator.cx.interner;
        let array_ptr_ty = interner.intern(TyKind::RawPtr(array_ty, Mutability::Mut));
        let slice_ty = interner.intern(TyKind::Slice(element));
        let slice_ptr_ty = interner.intern(TyKind::RawPtr(slice_ty, Mutability::Mut));
        let array_ptr = self.new_temp(array_ptr_ty);
        let slice_ptr = self.new_temp(slice_ptr_ty);
        let array_place = std::mem::replace(
            &mut self.place,
            Place::local(slice_ptr).project(PlaceElem::Deref),
        );
        let slice_block = self.drop_loop_trio_for_slice(element);
        self.place = array_place;
        let statements = vec![
            self.assign(
                Place::local(array_ptr),
                Rvalue::RawPtr(RawPtrKind::Mut, self.place.clone()),
            ),
            self.assign(
                Place::local(slice_ptr),
                Rvalue::Cast(
                    CastKind::PointerCoercion(PointerCoercion::Unsize, CoercionSource::Implicit),
                    Operand::Move(Place::local(array_ptr)),
                    slice_ptr_ty,
                ),
            ),
        ];
        self.new_block_with_statements(
            self.unwind,
            statements,
            TerminatorKind::Goto {
                target: slice_block,
            },
        )
    }

    /// The loops dropping the slice `self.place` (`*_n`) points to, on the
    /// normal path and when an element's drop unwinds.
    pub(super) fn drop_loop_trio_for_slice(&mut self, element: Ty) -> BasicBlock {
        let usize = self
            .elaborator
            .cx
            .interner
            .intern(TyKind::Uint(UintTy::Usize));
        let len = self.new_temp(usize);
        let cur = self.new_temp(usize);
        let unwind = self
            .unwind
            .map(|unwind| self.drop_loop(unwind, cur, len, element, Unwind::InCleanup));
        let loop_block = self.drop_loop(self.succ, cur, len, element, unwind);
        let zero = self.constant_usize(0);
        let statements = vec![
            self.assign(
                Place::local(len),
                Rvalue::UnaryOp(
                    UnOp::PtrMetadata,
                    Operand::Copy(Place::local(self.place.local)),
                ),
            ),
            self.assign(Place::local(cur), Rvalue::Use(zero, WithRetag::Yes)),
        ];
        let drop_block = self.new_block_with_statements(
            unwind,
            statements,
            TerminatorKind::Goto { target: loop_block },
        );
        let reset = self.drop_flag_reset_block(DropFlagMode::Deep, drop_block, unwind);
        self.drop_flag_test_block(reset, self.succ, unwind)
    }
}
