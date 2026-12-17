//! Open drops of tuples, structs and enums: a ladder dropping each field
//! that needs it, and for an enum a switch on its variant first.

use bluing_hir::resolve::FieldOwner;
use bluing_ty::layout::POINTER_BITS;
use bluing_ty::ty::{AdtId, IntTy, Substs, Ty, TyKind};

use super::{DropCtxt, Unwind};
use crate::mir::{BasicBlock, Operand, Place, PlaceElem, Rvalue, SwitchTargets, TerminatorKind};

impl DropCtxt<'_, '_, '_> {
    pub(super) fn open_drop_for_tuple(&mut self, tys: &[Ty]) -> BasicBlock {
        let fields = (tys.iter().enumerate())
            .map(|(index, &ty)| {
                let subpath = self.elaborator.field_subpath(self.path, index);
                (self.place.project(PlaceElem::Field(index, ty)), subpath)
            })
            .collect();
        let (succ, unwind) = self.drop_ladder_bottom();
        self.drop_ladder(fields, succ, unwind).0
    }

    pub(super) fn open_drop_for_adt(&mut self, adt: AdtId, substs: Substs) -> BasicBlock {
        let hir = self.elaborator.cx.hir;
        match adt {
            AdtId::Struct(id) => {
                let (succ, unwind) = self.drop_ladder_bottom();
                let place = self.place.clone();
                let fields =
                    self.move_paths_for_fields(&place, self.path, FieldOwner::Struct(id), substs);
                self.drop_ladder(fields, succ, unwind).0
            }
            AdtId::Enum(id) if hir.enums[id].variants.is_empty() => {
                self.new_block(self.unwind, TerminatorKind::Unreachable)
            }
            AdtId::Enum(id) => {
                let (succ, unwind) = self.drop_ladder_bottom();
                self.open_drop_for_multivariant(id, substs, succ, unwind).0
            }
        }
    }

    /// A switch on the variant, to a ladder dropping each variant's fields
    /// that are tracked (and a drop of the whole for those that are not).
    fn open_drop_for_multivariant(
        &mut self,
        id: bluing_hir::EnumId,
        substs: Substs,
        succ: BasicBlock,
        unwind: Unwind,
    ) -> (BasicBlock, Unwind) {
        let variants = self.elaborator.cx.hir.enums[id].variants.clone();
        let mut values = Vec::new();
        let mut normal_blocks = Vec::new();
        let mut unwind_blocks = Vec::new();
        let mut have_otherwise = false;
        let mut have_otherwise_with_drop_glue = false;
        for variant in variants {
            let owner = FieldOwner::Variant(variant);
            match self.elaborator.downcast_subpath(self.path, variant) {
                Some(variant_path) => {
                    let base = self.place.project(PlaceElem::Downcast(variant));
                    let fields = self.move_paths_for_fields(&base, variant_path, owner, substs);
                    let e = &mut *self.elaborator;
                    let discriminant = e.cx.discriminant_for_variant(e.consts, variant) as u128;
                    values.push(discriminant & ((1 << POINTER_BITS) - 1));
                    if let Unwind::To(unwind) = unwind {
                        // A half ladder of its own, so no unwinding block
                        // has two successors on cleanup paths.
                        let in_cleanup = vec![Unwind::InCleanup; fields.len() + 1];
                        let halfladder = self.drop_halfladder(&in_cleanup, unwind, &fields);
                        unwind_blocks.push(*halfladder.last().expect("a ladder"));
                    }
                    let (normal, _) = self.drop_ladder(fields, succ, unwind);
                    normal_blocks.push(normal);
                }
                None => {
                    have_otherwise = true;
                    let count = bluing_typeck::field_count(self.elaborator.cx.hir, owner);
                    for index in 0..count {
                        let e = &mut *self.elaborator;
                        let ty = e.env.field_ty(e.cx, e.consts, owner, index, substs);
                        if self.needs_drop(ty) {
                            have_otherwise_with_drop_glue = true;
                        }
                    }
                }
            }
        }
        if !have_otherwise {
            values.pop();
        } else if !have_otherwise_with_drop_glue {
            normal_blocks.push(self.goto_block(succ, unwind));
            if let Unwind::To(unwind) = unwind {
                unwind_blocks.push(self.goto_block(unwind, Unwind::InCleanup));
            }
        } else {
            normal_blocks.push(self.drop_block(succ, unwind));
            if let Unwind::To(unwind) = unwind {
                unwind_blocks.push(self.drop_block(unwind, Unwind::InCleanup));
            }
        }
        let normal = self.adt_switch_block(normal_blocks, &values, succ, unwind);
        let unwind = unwind
            .map(|unwind| self.adt_switch_block(unwind_blocks, &values, unwind, Unwind::InCleanup));
        (normal, unwind)
    }

    fn adt_switch_block(
        &mut self,
        blocks: Vec<BasicBlock>,
        values: &[u128],
        succ: BasicBlock,
        unwind: Unwind,
    ) -> BasicBlock {
        let isize = self
            .elaborator
            .cx
            .interner
            .intern(TyKind::Int(IntTy::Isize));
        let discr = Place::local(self.new_temp(isize));
        let assign = self.assign(discr.clone(), Rvalue::Discriminant(self.place.clone()));
        let switch = self.new_block_with_statements(
            unwind,
            vec![assign],
            TerminatorKind::SwitchInt {
                discr: Operand::Move(discr),
                targets: SwitchTargets {
                    values: values.iter().copied().zip(blocks.iter().copied()).collect(),
                    otherwise: *blocks.last().expect("a variant"),
                },
            },
        );
        self.drop_flag_test_block(switch, succ, unwind)
    }
}
