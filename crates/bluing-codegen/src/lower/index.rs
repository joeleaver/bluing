//! Elements of arrays and slices, as rustc's `codegen_place` projects
//! them (`rustc_codegen_ssa/src/mir/place.rs`): an element at an index
//! (a local's, or a constant one from the start or the end), and the
//! elements between two (a slice pattern's `..`), whose length a slice
//! subtracts from its own. A constant index is an offset of the place; a
//! local's moves its address.

use bluing_mir::mir::{Operand, Place, PlaceElem, PlaceTy};
use bluing_mir::mono::instance;
use bluing_ty::layout::FieldsShape;
use bluing_ty::ty::{Ty, TyKind};

use super::Unsupported;
use super::analyze::layout_of;
use super::function::FunctionCx;
use super::place::{PlaceRef, restrict};
use crate::abi::ValType;
use crate::wasm::instr::Instr;
use crate::wasm::num::Num;

/// An index into an array or slice.
enum Index {
    Constant(u64),
    /// In a wasm local.
    Local(u32),
}

impl FunctionCx<'_, '_, '_> {
    /// The element (or elements) of `place`, an array or slice, `elem`
    /// projects to.
    pub(super) fn project_element(
        &mut self,
        place: PlaceRef,
        elem: &PlaceElem,
    ) -> Result<PlaceRef, Unsupported> {
        match *elem {
            PlaceElem::Index(local) => {
                self.push_operand(&Operand::Copy(Place::local(local)))?;
                let index = self.new_local(ValType::I32);
                self.code.push(Instr::LocalSet(index));
                Ok(self.project_index(&place, Index::Local(index)))
            }
            PlaceElem::ConstantIndex {
                offset,
                from_end: false,
                ..
            } => Ok(self.project_index(&place, Index::Constant(offset))),
            PlaceElem::ConstantIndex {
                offset,
                from_end: true,
                ..
            } => {
                // The length less the offset (only a slice is indexed
                // from its end).
                let len = place.meta.expect("a slice has its length");
                let index = self.new_local(ValType::I32);
                self.code.extend([
                    Instr::LocalGet(len),
                    Instr::I32Const(offset as i32),
                    Instr::Num(Num::I32Sub),
                    Instr::LocalSet(index),
                ]);
                Ok(self.project_index(&place, Index::Local(index)))
            }
            PlaceElem::Subslice { from, to, from_end } => {
                let mut subslice = self.project_index(&place, Index::Constant(from));
                // An array's elements are an array; a slice's, a slice
                // shorter by those left out.
                let ty = self.projected_ty(&place, elem);
                subslice.layout = layout_of(self.ev, ty, self.substs);
                subslice.ty = ty;
                if subslice.layout.is_unsized() {
                    assert!(from_end, "a slice's subslice is from its end");
                    let len = place.meta.expect("a slice has its length");
                    let rest = self.new_local(ValType::I32);
                    self.code.extend([
                        Instr::LocalGet(len),
                        Instr::I32Const((from + to) as i32),
                        Instr::Num(Num::I32Sub),
                        Instr::LocalSet(rest),
                    ]);
                    subslice.meta = Some(rest);
                }
                Ok(subslice)
            }
            _ => unreachable!("`{elem:?}` is not an element"),
        }
    }

    /// The type `elem` projects `place` to.
    fn projected_ty(&mut self, place: &PlaceRef, elem: &PlaceElem) -> Ty {
        let ty = (PlaceTy::from_ty(place.ty))
            .projection_ty(elem, &mut self.ev.cx.interner)
            .ty;
        instance::monomorphize(self.ev, ty, self.substs)
    }

    /// The element of `place`, an array or slice, at `index` (rustc's
    /// `project_index`).
    fn project_index(&mut self, place: &PlaceRef, index: Index) -> PlaceRef {
        let FieldsShape::Array { stride, .. } = place.layout.fields else {
            unreachable!("an array or slice's elements are evenly apart")
        };
        let element = match *self.ev.cx.interner.kind(place.ty) {
            TyKind::Array(element, _) | TyKind::Slice(element) => element,
            ref other => unreachable!("an element of {other:?}"),
        };
        let layout = layout_of(self.ev, element, self.substs);
        match index {
            Index::Constant(index) => {
                let offset = stride * index;
                PlaceRef {
                    base: place.base,
                    offset: place.offset + offset,
                    ty: element,
                    align: restrict(place.align, offset),
                    layout,
                    meta: None,
                }
            }
            // The address moves by the index's elements; an element is
            // aligned as far as its size says.
            Index::Local(index) => {
                let base = self.new_local(ValType::I32);
                self.code.extend([
                    Instr::LocalGet(place.base),
                    Instr::LocalGet(index),
                    Instr::I32Const(stride as i32),
                    Instr::Num(Num::I32Mul),
                    Instr::Num(Num::I32Add),
                    Instr::LocalSet(base),
                ]);
                PlaceRef {
                    base,
                    offset: place.offset,
                    ty: element,
                    align: restrict(place.align, layout.size),
                    layout,
                    meta: None,
                }
            }
        }
    }
}
