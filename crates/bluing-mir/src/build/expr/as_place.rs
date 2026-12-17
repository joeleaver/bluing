//! Expressions as places: what the code reads, writes or borrows.

use bluing_base::TextRange;
use bluing_ty::ty::{Mutability, Region, TyKind};

use crate::build::{BlockAnd, BlockAndExt, Builder, ForGuard, unpack};
use crate::mir::{
    AssertKind, BasicBlock, BinOp, BorrowKind, Constant, ConstantValue, FakeBorrowKind,
    FakeReadCause, Local, LocalDecl, LocalInfo, Operand, Place, PlaceElem, RawPtrKind, Rvalue,
    SourceInfo, UnOp,
};
use crate::thir::{ExprId, ExprKind};

impl Builder<'_, '_> {
    /// The place `expr` is, making a temporary for a value that is not one.
    /// Code run later may change what the place holds (borrow checking
    /// sees to it).
    pub(in crate::build) fn as_place(
        &mut self,
        block: BasicBlock,
        expr: ExprId,
    ) -> BlockAnd<Place> {
        self.expr_as_place(block, expr, Mutability::Mut, None)
    }

    /// [`Self::as_place`] for a place only read: a temporary made for it is
    /// immutable.
    pub(in crate::build) fn as_read_only_place(
        &mut self,
        block: BasicBlock,
        expr: ExprId,
    ) -> BlockAnd<Place> {
        self.expr_as_place(block, expr, Mutability::Not, None)
    }

    /// `fake_borrow_temps` collects, inside an index expression, the fake
    /// borrows that keep the bases of slice indexes from changing until
    /// the last index is evaluated.
    fn expr_as_place(
        &mut self,
        mut block: BasicBlock,
        expr_id: ExprId,
        mutability: Mutability,
        fake_borrow_temps: Option<&mut Vec<Local>>,
    ) -> BlockAnd<Place> {
        let expr = &self.thir.exprs[expr_id];
        match expr.kind {
            ExprKind::Scope {
                scope,
                value,
                lint_level,
            } => self.in_scope(scope, lint_level, |this| {
                this.expr_as_place(block, value, mutability, fake_borrow_temps)
            }),
            ExprKind::Field { lhs, index } => {
                let ty = expr.ty;
                let place =
                    unpack!(block = self.expr_as_place(block, lhs, mutability, fake_borrow_temps));
                block.and(place.project(PlaceElem::Field(index, ty)))
            }
            ExprKind::Deref { arg } => {
                let place =
                    unpack!(block = self.expr_as_place(block, arg, mutability, fake_borrow_temps));
                block.and(place.project(PlaceElem::Deref))
            }
            ExprKind::Index { lhs, index } => self.lower_index_expression(
                block,
                lhs,
                index,
                mutability,
                fake_borrow_temps,
                expr.range,
            ),
            ExprKind::VarRef { local } => {
                let place = if self.is_bound_var_in_guard(local) {
                    let reference = self.var_local_id(local, ForGuard::RefWithinGuard);
                    Place::local(reference).project(PlaceElem::Deref)
                } else {
                    Place::local(self.var_local_id(local, ForGuard::OutsideGuard))
                };
                block.and(place)
            }
            _ => {
                // Not a place: the value goes in a temporary.
                let temp_lifetime = expr.temp_lifetime;
                let temp = unpack!(block = self.as_temp(block, temp_lifetime, expr_id, mutability));
                block.and(Place::local(temp))
            }
        }
    }

    /// `base[index]`, with its bounds check. Fake borrows keep the slices
    /// indexed (`x[1][{ x = y; 2 }]`) from changing until every index is
    /// evaluated.
    fn lower_index_expression(
        &mut self,
        mut block: BasicBlock,
        base: ExprId,
        index: ExprId,
        mutability: Mutability,
        fake_borrow_temps: Option<&mut Vec<Local>>,
        range: TextRange,
    ) -> BlockAnd<Place> {
        let mut base_fake_borrow_temps = Vec::new();
        let is_outermost_index = fake_borrow_temps.is_none();
        let fake_borrow_temps = fake_borrow_temps.unwrap_or(&mut base_fake_borrow_temps);
        let base_place =
            unpack!(block = self.expr_as_place(block, base, mutability, Some(fake_borrow_temps)));
        // A fresh temporary: nothing changes the index after the check.
        let index_lifetime = self.thir.exprs[index].temp_lifetime;
        let idx = unpack!(block = self.as_temp(block, index_lifetime, index, Mutability::Not));
        block = self.bounds_check(block, &base_place, idx, range);
        if is_outermost_index {
            for &temp in fake_borrow_temps.iter() {
                self.cfg.push_fake_read(
                    block,
                    self.source_info(range),
                    FakeReadCause::ForIndex,
                    Place::local(temp),
                );
            }
        } else {
            self.add_fake_borrows_of_base(&base_place, block, fake_borrow_temps, range);
        }
        block.and(base_place.project(PlaceElem::Index(idx)))
    }

    fn bounds_check(
        &mut self,
        block: BasicBlock,
        slice: &Place,
        index: Local,
        range: TextRange,
    ) -> BasicBlock {
        let len = len_of_slice_or_array(self, block, slice.clone(), range);
        let bool_ty = self.cx.interner.bool();
        let lt = self.temp(bool_ty, range);
        let compare = Rvalue::BinaryOp(
            BinOp::Lt,
            Box::new((Operand::Copy(Place::local(index)), len.to_copy())),
        );
        self.cfg
            .push_assign(block, self.source_info(range), lt.clone(), compare);
        let msg = AssertKind::BoundsCheck {
            len,
            index: Operand::Copy(Place::local(index)),
        };
        self.assert(block, Operand::Move(lt), true, msg, range)
    }

    /// For an index into a slice inside another index expression, fake
    /// borrows of the references the slice is behind, so they cannot
    /// change (assigning to a slice itself is impossible).
    fn add_fake_borrows_of_base(
        &mut self,
        base_place: &Place,
        block: BasicBlock,
        fake_borrow_temps: &mut Vec<Local>,
        range: TextRange,
    ) {
        let base_ty = self.place_ty(base_place);
        if !matches!(self.cx.interner.kind(base_ty), TyKind::Slice(_)) {
            return;
        }
        for (prefix, elem) in base_place.iter_projections().rev() {
            match elem {
                PlaceElem::Deref => {
                    let pointer_ty = self.place_ty(&prefix);
                    let borrow_ty = self.cx.interner.intern(TyKind::Ref(
                        Region::Erased,
                        pointer_ty,
                        Mutability::Not,
                    ));
                    let temp = self.push_local(LocalDecl {
                        mutability: Mutability::Mut,
                        ty: borrow_ty,
                        source_info: SourceInfo::outermost(range),
                        info: LocalInfo::Temp,
                    });
                    let borrow = Rvalue::Ref(BorrowKind::Fake(FakeBorrowKind::Shallow), prefix);
                    self.cfg.push_assign(
                        block,
                        self.source_info(range),
                        Place::local(temp),
                        borrow,
                    );
                    fake_borrow_temps.push(temp);
                }
                PlaceElem::Index(_) => {
                    let indexed = self.place_ty(&prefix);
                    match self.cx.interner.kind(indexed) {
                        // The index into the outer slice borrowed it already.
                        TyKind::Slice(_) => break,
                        TyKind::Array(..) => {}
                        other => unreachable!("an index into {other:?}"),
                    }
                }
                PlaceElem::Field(..)
                | PlaceElem::Downcast(_)
                | PlaceElem::ConstantIndex { .. }
                | PlaceElem::Subslice { .. } => {}
            }
        }
    }
}

/// The length of the array or slice in `place`: a constant for an array,
/// and for a slice its pointer's metadata.
pub(in crate::build) fn len_of_slice_or_array(
    builder: &mut Builder<'_, '_>,
    block: BasicBlock,
    place: Place,
    range: TextRange,
) -> Operand {
    let place_ty = builder.place_ty(&place);
    match builder.cx.interner.kind(place_ty).clone() {
        TyKind::Array(_, len) => {
            // A use of the array, for borrow and initialization checking.
            builder.cfg.push_fake_read(
                block,
                builder.source_info(range),
                FakeReadCause::ForIndex,
                place,
            );
            let usize_ty = builder.cx.interner.usize();
            Operand::Constant(Box::new(Constant {
                ty: usize_ty,
                value: ConstantValue::Ty(len),
            }))
        }
        TyKind::Slice(_) => {
            let local_ty = builder.local_decls[place.local.index()].ty;
            let trivially_copied = matches!(
                builder.cx.interner.kind(local_ty),
                TyKind::Ref(_, _, Mutability::Not) | TyKind::RawPtr(..)
            );
            let pointer = if place.projection == [PlaceElem::Deref] && trivially_copied {
                // The reference itself gives the length (not a `&mut`,
                // which must not be copied for borrow checking).
                Operand::Copy(Place::local(place.local))
            } else {
                let pointer_ty = builder
                    .cx
                    .interner
                    .intern(TyKind::RawPtr(place_ty, Mutability::Not));
                let pointer = builder.temp(pointer_ty, range);
                let raw = Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, place);
                builder
                    .cfg
                    .push_assign(block, builder.source_info(range), pointer.clone(), raw);
                Operand::Move(pointer)
            };
            let usize_ty = builder.cx.interner.usize();
            let len = builder.temp(usize_ty, range);
            let metadata = Rvalue::UnaryOp(UnOp::PtrMetadata, pointer);
            builder
                .cfg
                .push_assign(block, builder.source_info(range), len.clone(), metadata);
            Operand::Move(len)
        }
        other => unreachable!("the length of {other:?}"),
    }
}
