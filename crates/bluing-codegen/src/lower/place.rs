//! Places in linear memory: a local in the frame (`frame.rs`), or what a
//! pointer points to, and their fields. A [`PlaceRef`] is an address in a
//! wasm local plus a constant offset, with the alignment known there, as
//! rustc's `PlaceRef` is a pointer and an alignment (and an unsized
//! place's metadata); elements are `index.rs`'s. A value of a scalar or
//! pair layout is loaded and stored as its scalars, at the offsets its
//! layout gives (rustc's `OperandRef::store` and `load_operand`).

use std::rc::Rc;

use bluing_mir::mir::{Place, PlaceElem};
use bluing_mir::mono::instance;
use bluing_ty::layout::abi::align_to;
use bluing_ty::layout::{BackendRepr, Integer, Layout, Primitive, Scalar};
use bluing_ty::ty::{FloatTy, Ty, TyKind};

use super::Unsupported;
use super::analyze::{layout_of, variant_index};
use super::function::{FunctionCx, LocalRef, scalars_of};
use crate::abi::{ValType, primitive_vals};
use crate::wasm::instr::{Instr, Load, MemArg, Store};
use crate::wasm::num::Num;

/// A place in memory.
#[derive(Clone, Debug)]
pub(super) struct PlaceRef {
    /// The wasm local holding the address the place is at, less `offset`.
    pub base: u32,
    pub offset: u64,
    pub ty: Ty,
    pub layout: Rc<Layout>,
    /// The alignment known at the place's address.
    pub align: u64,
    /// For an unsized place, the wasm local holding its metadata (a
    /// slice's or `str`'s length; rustc's `llextra`).
    pub meta: Option<u32>,
}

/// The alignment known at `offset` bytes past an address aligned to
/// `align` (rustc's `Align::restrict_for_offset`).
pub(super) fn restrict(align: u64, offset: u64) -> u64 {
    if offset == 0 {
        align
    } else {
        align.min(1 << offset.trailing_zeros())
    }
}

impl FunctionCx<'_, '_, '_> {
    /// The place in memory `place` is, or `None` for an operand local (and
    /// its fields, which `operand.rs` reads) or a zero-sized local.
    pub fn memory_place(&mut self, place: &Place) -> Result<Option<PlaceRef>, Unsupported> {
        let mut projection = &place.projection[..];
        let mut current = match self.locals[place.local.index()].clone() {
            LocalRef::Place(place) => place,
            // Through a pointer in an operand local: runtime MIR
            // dereferences first only.
            LocalRef::Operand { scalars, .. } if projection.first() == Some(&PlaceElem::Deref) => {
                let ty = self.body.local(place.local).ty;
                let ty = instance::monomorphize(self.ev, ty, self.substs);
                let pointer: Vec<u32> = scalars.into_iter().flatten().collect();
                projection = &projection[1..];
                self.pointee(&pointer, ty)
            }
            LocalRef::Operand { .. } | LocalRef::Zst | LocalRef::Unused => return Ok(None),
        };
        for elem in projection {
            current = self.project(current, elem)?;
        }
        Ok(Some(current))
    }

    /// The place a pointer of type `ty` points to: its address in wasm
    /// local `pointer[0]`, and for a wide pointer, its metadata in
    /// `pointer[1]`.
    fn pointee(&mut self, pointer: &[u32], ty: Ty) -> PlaceRef {
        let pointee = match *self.ev.cx.interner.kind(ty) {
            TyKind::Ref(_, pointee, _) | TyKind::RawPtr(pointee, _) => pointee,
            _ => unreachable!("dereferencing what is not a pointer"),
        };
        let layout = layout_of(self.ev, pointee, self.substs);
        let meta = match pointer {
            [_] => None,
            [_, meta] => Some(*meta),
            _ => unreachable!("a pointer is one or two values"),
        };
        assert_eq!(
            meta.is_some(),
            layout.is_unsized(),
            "a wide pointer's pointee is unsized"
        );
        PlaceRef {
            base: pointer[0],
            offset: 0,
            ty: pointee,
            align: layout.align,
            layout,
            meta,
        }
    }

    fn project(&mut self, place: PlaceRef, elem: &PlaceElem) -> Result<PlaceRef, Unsupported> {
        match *elem {
            PlaceElem::Deref => {
                // The pointer, read from memory into wasm locals.
                self.load(&place);
                let pointer: Vec<u32> = (scalars_of(&place.layout).iter())
                    .map(|_| self.new_local(ValType::I32))
                    .collect();
                for &local in pointer.iter().rev() {
                    self.code.push(Instr::LocalSet(local));
                }
                Ok(self.pointee(&pointer, place.ty))
            }
            PlaceElem::Field(field, ty) => {
                let offset = place.layout.fields.offset(field);
                let layout = layout_of(self.ev, ty, self.substs);
                // An unsized last field has the place's metadata.
                let meta = if layout.is_unsized() {
                    place.meta
                } else {
                    None
                };
                Ok(PlaceRef {
                    base: place.base,
                    offset: place.offset + offset,
                    ty: instance::monomorphize(self.ev, ty, self.substs),
                    align: restrict(place.align, offset),
                    layout,
                    meta,
                })
            }
            // The same place, with the variant's layout.
            PlaceElem::Downcast(variant) => {
                let index = variant_index(self.ev, variant);
                let layout = self.variant_layout(place.ty, &place.layout, index);
                Ok(PlaceRef {
                    layout: Rc::new(layout),
                    ..place
                })
            }
            PlaceElem::Index(_) | PlaceElem::ConstantIndex { .. } | PlaceElem::Subslice { .. } => {
                self.project_element(place, elem)
            }
        }
    }

    /// Pushes the address of `place`.
    pub fn push_address(&mut self, place: &PlaceRef) {
        self.code.push(Instr::LocalGet(place.base));
        if place.offset != 0 {
            self.code.push(Instr::I32Const(place.offset as i32));
            self.code.push(Instr::Num(Num::I32Add));
        }
    }

    /// The memory argument of an access of `size` bytes at `offset` within
    /// `place`.
    fn mem_arg(place: &PlaceRef, offset: u64, size: u64) -> MemArg {
        let align = restrict(place.align, offset).min(size);
        MemArg {
            align: align.trailing_zeros(),
            offset: u32::try_from(place.offset + offset).expect("an offset fits wasm32"),
        }
    }

    /// The scalars of `layout`, a scalar or pair, with their offsets.
    fn scalars_at(layout: &Layout) -> Vec<(Scalar, u64)> {
        match layout.backend_repr {
            BackendRepr::Scalar(a) => vec![(a, 0)],
            BackendRepr::ScalarPair(a, b) => vec![(a, 0), (b, align_to(a.size(), b.align()))],
            BackendRepr::Memory { .. } => unreachable!("a value in memory is not loaded"),
        }
    }

    /// Pushes the value of `place`, of a scalar or pair layout.
    pub fn load(&mut self, place: &PlaceRef) {
        for (scalar, offset) in Self::scalars_at(&place.layout) {
            // A 128-bit integer is two `i64`s, the low half first.
            for (load, size, at) in load_of(scalar.primitive()) {
                self.code.push(Instr::LocalGet(place.base));
                let arg = Self::mem_arg(place, offset + at, size);
                self.code.push(Instr::Load(load, arg));
            }
        }
    }

    /// Pops a value of `place`'s layout, a scalar or pair, into it.
    pub fn store(&mut self, place: &PlaceRef) {
        // The values, popped into locals, last first.
        let mut values = Vec::new();
        for scalar in scalars_of(&place.layout) {
            for ty in primitive_vals(scalar.primitive()) {
                values.push(self.new_local(ty));
            }
        }
        for &value in values.iter().rev() {
            self.code.push(Instr::LocalSet(value));
        }
        let mut values = values.into_iter();
        for (scalar, offset) in Self::scalars_at(&place.layout) {
            for (store, size, at) in store_of(scalar.primitive()) {
                let value = values.next().expect("a value per store");
                self.code.push(Instr::LocalGet(place.base));
                self.code.push(Instr::LocalGet(value));
                let arg = Self::mem_arg(place, offset + at, size);
                self.code.push(Instr::Store(store, arg));
            }
        }
    }

    /// Copies the value at `src` to `dst`, of the same layout (rustc's
    /// `memcpy_ty` for a value in memory).
    pub fn copy(&mut self, dst: &PlaceRef, src: &PlaceRef) {
        let size = dst.layout.size;
        if size == 0 {
            return;
        }
        self.push_address(dst);
        self.push_address(src);
        let size = i32::try_from(size).expect("a value fits wasm32");
        self.code.push(Instr::I32Const(size));
        self.code.push(Instr::MemoryCopy);
    }

    /// Pushes the value at `place`, of `size` bytes (at most 4), as the
    /// integer it is passed as (`PassMode::Cast`): its bytes, little
    /// end first, and zeros above them.
    pub fn load_cast(&mut self, place: &PlaceRef, size: u64) {
        for (load, _, at, bytes) in cast_parts(size) {
            self.code.push(Instr::LocalGet(place.base));
            self.code
                .push(Instr::Load(load, Self::mem_arg(place, at, bytes)));
            if at != 0 {
                self.code.push(Instr::I32Const(at as i32 * 8));
                self.code.push(Instr::Num(Num::I32Shl));
                self.code.push(Instr::Num(Num::I32Or));
            }
        }
    }

    /// Pops an integer a value of `size` bytes is passed as
    /// (`PassMode::Cast`) into `place`.
    pub fn store_cast(&mut self, place: &PlaceRef, size: u64) {
        let value = self.new_local(ValType::I32);
        self.code.push(Instr::LocalSet(value));
        for (_, store, at, bytes) in cast_parts(size) {
            self.code.push(Instr::LocalGet(place.base));
            self.code.push(Instr::LocalGet(value));
            if at != 0 {
                self.code.push(Instr::I32Const(at as i32 * 8));
                self.code.push(Instr::Num(Num::I32ShrU));
            }
            self.code
                .push(Instr::Store(store, Self::mem_arg(place, at, bytes)));
        }
    }
}

/// The parts a value of `size` bytes passed as an integer is loaded in:
/// each part's load and store, offset and size, none past the value.
fn cast_parts(size: u64) -> Vec<(Load, Store, u64, u64)> {
    match size {
        1 => vec![(Load::I32U8U, Store::I32U8, 0, 1)],
        2 => vec![(Load::I32U16U, Store::I32U16, 0, 2)],
        3 => vec![
            (Load::I32U16U, Store::I32U16, 0, 2),
            (Load::I32U8U, Store::I32U8, 2, 1),
        ],
        4 => vec![(Load::I32, Store::I32, 0, 4)],
        _ => unreachable!("a value passed as an integer has 1 to 4 bytes"),
    }
}

/// The loads of a primitive: each load, its size, and its offset in the
/// primitive. A narrow integer is extended as its signedness says, as
/// Bluing holds it.
fn load_of(primitive: Primitive) -> Vec<(Load, u64, u64)> {
    match primitive {
        Primitive::Int(Integer::I8, true) => vec![(Load::I32U8S, 1, 0)],
        Primitive::Int(Integer::I8, false) => vec![(Load::I32U8U, 1, 0)],
        Primitive::Int(Integer::I16, true) => vec![(Load::I32U16S, 2, 0)],
        Primitive::Int(Integer::I16, false) => vec![(Load::I32U16U, 2, 0)],
        Primitive::Int(Integer::I32, _) | Primitive::Pointer => vec![(Load::I32, 4, 0)],
        Primitive::Int(Integer::I64, _) => vec![(Load::I64, 8, 0)],
        Primitive::Int(Integer::I128, _) => vec![(Load::I64, 8, 0), (Load::I64, 8, 8)],
        Primitive::Float(FloatTy::F32) => vec![(Load::F32, 4, 0)],
        Primitive::Float(FloatTy::F64) => vec![(Load::F64, 8, 0)],
    }
}

/// The stores of a primitive, as [`load_of`].
fn store_of(primitive: Primitive) -> Vec<(Store, u64, u64)> {
    match primitive {
        Primitive::Int(Integer::I8, _) => vec![(Store::I32U8, 1, 0)],
        Primitive::Int(Integer::I16, _) => vec![(Store::I32U16, 2, 0)],
        Primitive::Int(Integer::I32, _) | Primitive::Pointer => vec![(Store::I32, 4, 0)],
        Primitive::Int(Integer::I64, _) => vec![(Store::I64, 8, 0)],
        Primitive::Int(Integer::I128, _) => vec![(Store::I64, 8, 0), (Store::I64, 8, 8)],
        Primitive::Float(FloatTy::F32) => vec![(Store::F32, 4, 0)],
        Primitive::Float(FloatTy::F64) => vec![(Store::F64, 8, 0)],
    }
}
