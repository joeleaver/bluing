//! Places in memory, their projections, and access to the memory they
//! are in: every access checks the pointer (provenance, liveness, bounds
//! and alignment) and, for writes, that the memory may be written, as
//! rustc's compile-time machine does.

use std::rc::Rc;

use bluing_hir::VariantId;
use bluing_ty::layout::{BackendRepr, FieldsShape, Layout, Variants};
use bluing_ty::ty::{Const, Ty, TyKind};

use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::memory::{Allocation, GlobalAlloc, Range};
use super::value::{AllocId, Pointer, Scalar};
use crate::mir::{Place as MirPlace, PlaceElem};

/// A place in memory holding a value of `ty`: its pointer, and for a
/// slice or `str` its length.
#[derive(Clone, Debug)]
pub struct Place {
    pub ptr: Pointer,
    pub meta: Option<u64>,
    pub ty: Ty,
    pub layout: Rc<Layout>,
}

impl Interp<'_, '_, '_> {
    /// The place `place` of the current frame is.
    pub fn eval_place(&mut self, place: &MirPlace) -> EvalResult<Place> {
        let mut current = self.frame().locals[place.local.index()]
            .clone()
            .ok_or(EvalError::DeadLocal)?;
        for elem in &place.projection {
            current = self.project(current, elem)?;
        }
        Ok(current)
    }

    fn project(&mut self, base: Place, elem: &PlaceElem) -> EvalResult<Place> {
        match elem {
            PlaceElem::Deref => {
                let value = self.read_immediate_from(&base)?;
                self.deref_value(&base.ty, value)
            }
            &PlaceElem::Field(index, ty) => {
                let ty = self.monomorphize(ty);
                self.field(&base, index, ty)
            }
            PlaceElem::Index(local) => {
                let index_place = self.frame().locals[local.index()]
                    .clone()
                    .ok_or(EvalError::DeadLocal)?;
                let index = self.read_scalar_from(&index_place)?;
                let index = self.scalar_to_u64(index)?;
                self.index(&base, index)
            }
            &PlaceElem::ConstantIndex {
                offset,
                min_length,
                from_end,
            } => {
                let len = self.len_of(&base)?;
                assert!(len >= min_length, "a slice pattern checked the length");
                let index = if from_end { len - offset } else { offset };
                self.index(&base, index)
            }
            &PlaceElem::Subslice { from, to, from_end } => self.subslice(&base, from, to, from_end),
            &PlaceElem::Downcast(variant) => Ok(self.downcast(&base, variant)),
        }
    }

    /// The place a pointer or reference value of type `ty` points to.
    pub fn deref_value(&mut self, ty: &Ty, value: super::value::Immediate) -> EvalResult<Place> {
        let pointee = match self.ev.cx.interner.kind(*ty) {
            TyKind::Ref(_, pointee, _) | TyKind::RawPtr(pointee, _) => *pointee,
            other => unreachable!("a dereference of {other:?}"),
        };
        let layout = self.layout_of(pointee)?;
        let (ptr, meta) = match value {
            super::value::Immediate::Scalar(scalar) => (scalar.to_pointer(), None),
            super::value::Immediate::ScalarPair(ptr, len) => {
                (ptr.to_pointer(), Some(self.scalar_to_u64(len)?))
            }
            super::value::Immediate::Uninit => return Err(EvalError::UninitData),
        };
        Ok(Place {
            ptr,
            meta,
            ty: pointee,
            layout,
        })
    }

    /// Field `index` of `base`, of type `ty`.
    pub fn field(&mut self, base: &Place, index: usize, ty: Ty) -> EvalResult<Place> {
        let offset = base.layout.fields.offset(index);
        let layout = self.layout_of(ty)?;
        // The unsized last field of a struct has the struct's length.
        let meta = if layout.is_unsized() { base.meta } else { None };
        Ok(Place {
            ptr: base.ptr.wrapping_offset(offset),
            meta,
            ty,
            layout,
        })
    }

    /// `base`, an enum's place, with the layout of its variant `variant`.
    /// A variant other than the one a single-variant layout is has no
    /// values, and its fields are all at offset 0, as rustc lays it out.
    pub fn downcast(&mut self, base: &Place, variant: VariantId) -> Place {
        let index = self.variant_index(variant);
        let layout = match &base.layout.variants {
            Variants::Multiple { variants, .. } => {
                let variant = &variants[index as usize];
                Rc::new(Layout {
                    size: variant.size,
                    align: base.layout.align,
                    backend_repr: variant.backend_repr,
                    fields: FieldsShape::Arbitrary {
                        offsets: variant.field_offsets.clone(),
                        in_memory_order: variant.fields_in_memory_order.clone(),
                    },
                    largest_niche: variant.largest_niche,
                    uninhabited: variant.uninhabited,
                    variants: Variants::Single { index },
                    unadjusted_abi_align: base.layout.unadjusted_abi_align,
                })
            }
            Variants::Single { index: only } if *only == index => base.layout.clone(),
            Variants::Single { .. } | Variants::Empty => {
                let owner = bluing_hir::resolve::FieldOwner::Variant(variant);
                let count = bluing_typeck::field_count(self.ev.cx.hir, owner);
                Rc::new(Layout {
                    size: 0,
                    align: 1,
                    backend_repr: BackendRepr::Memory { sized: true },
                    fields: FieldsShape::Arbitrary {
                        offsets: vec![0; count],
                        in_memory_order: (0..count as u32).collect(),
                    },
                    largest_niche: None,
                    uninhabited: true,
                    variants: Variants::Single { index },
                    unadjusted_abi_align: 1,
                })
            }
        };
        Place {
            layout,
            ..base.clone()
        }
    }

    /// The element `index` of the array or slice `base` (bounds checked by
    /// the MIR before).
    pub fn index(&mut self, base: &Place, index: u64) -> EvalResult<Place> {
        let element = element_ty(&mut self.ev.cx.interner, base.ty);
        let layout = self.layout_of(element)?;
        let len = self.len_of(base)?;
        if index >= len {
            return Err(EvalError::BoundsCheck { len, index });
        }
        Ok(Place {
            ptr: base.ptr.wrapping_offset(index * layout.size),
            meta: None,
            ty: element,
            layout,
        })
    }

    fn subslice(&mut self, base: &Place, from: u64, to: u64, from_end: bool) -> EvalResult<Place> {
        let len = self.len_of(base)?;
        let element = element_ty(&mut self.ev.cx.interner, base.ty);
        let element_size = self.layout_of(element)?.size;
        let (ty, meta) = match self.ev.cx.interner.kind(base.ty) {
            TyKind::Slice(_) => (base.ty, Some(len - from - to)),
            _ => {
                let count = if from_end { len - from - to } else { to - from };
                let ty = self
                    .ev
                    .cx
                    .interner
                    .intern(TyKind::Array(element, Const::Value(u128::from(count))));
                (ty, None)
            }
        };
        let layout = self.layout_of(ty)?;
        Ok(Place {
            ptr: base.ptr.wrapping_offset(from * element_size),
            meta,
            ty,
            layout,
        })
    }

    /// The length of the array or slice in `place`.
    pub fn len_of(&mut self, place: &Place) -> EvalResult<u64> {
        match self.ev.cx.interner.kind(place.ty) {
            TyKind::Array(_, Const::Value(len)) => Ok(*len as u64),
            TyKind::Slice(_) | TyKind::Str => Ok(place.meta.expect("a slice place has a length")),
            other => unreachable!("the length of {other:?}"),
        }
    }

    /// The size of the value in `place` (an unsized one's from its
    /// length).
    pub fn size_of(&mut self, place: &Place) -> EvalResult<u64> {
        if !place.layout.is_unsized() {
            return Ok(place.layout.size);
        }
        let len = place.meta.expect("an unsized place has a length");
        // A struct ending in a slice is its sized prefix and the tail.
        let (prefix, tail_ty) = match self.ev.cx.interner.kind(place.ty) {
            TyKind::Str | TyKind::Slice(_) => (0, place.ty),
            _ => {
                let tail_index = place.layout.fields.count() - 1;
                let offset = place.layout.fields.offset(tail_index);
                (offset, self.struct_tail_ty(place.ty))
            }
        };
        let element = element_ty(&mut self.ev.cx.interner, tail_ty);
        let element_size = self.layout_of(element)?.size;
        let size = prefix.saturating_add(len.saturating_mul(element_size));
        Ok(bluing_ty::layout::abi::align_to(size, place.layout.align))
    }

    fn struct_tail_ty(&mut self, mut ty: Ty) -> Ty {
        loop {
            match self.ev.cx.interner.kind(ty).clone() {
                TyKind::Adt(bluing_ty::ty::AdtId::Struct(id), substs) => {
                    let owner = bluing_hir::resolve::FieldOwner::Struct(id);
                    let last = bluing_typeck::field_count(self.ev.cx.hir, owner) - 1;
                    ty = self
                        .ev
                        .env
                        .field_ty(self.ev.cx, self.ev.q, owner, last, substs);
                }
                _ => return ty,
            }
        }
    }

    /// Checks an access of `size` bytes through `ptr`, aligned to `align`,
    /// and resolves a static it points to; returns the allocation and
    /// offset, `None` for an access of no bytes.
    pub fn check_access(
        &mut self,
        ptr: Pointer,
        size: u64,
        align: u64,
    ) -> EvalResult<Option<(AllocId, u64)>> {
        let Some(provenance) = ptr.provenance else {
            if size == 0 && ptr.offset.is_multiple_of(align) {
                return Ok(None);
            }
            if !ptr.offset.is_multiple_of(align) && size == 0 {
                return Err(EvalError::AlignmentCheckFailed {
                    has: 1 << ptr.offset.trailing_zeros().min(31),
                    required: align,
                });
            }
            return Err(EvalError::DanglingInt {
                addr: ptr.offset,
                size,
            });
        };
        let alloc = provenance.alloc;
        if Some(alloc) == self.static_root && !self.stack.is_empty() {
            return Err(EvalError::RecursiveStatic);
        }
        self.resolve_global(alloc)?;
        let (alloc_size, alloc_align) = {
            let allocation = self.allocation(alloc)?;
            (allocation.size(), allocation.align)
        };
        if ptr
            .offset
            .checked_add(size)
            .is_none_or(|end| end > alloc_size)
        {
            return Err(EvalError::OutOfBounds {
                alloc,
                alloc_size,
                offset: ptr.offset,
                size,
            });
        }
        let offset_align = if ptr.offset == 0 {
            alloc_align
        } else {
            1 << ptr.offset.trailing_zeros().min(31)
        };
        let has = alloc_align.min(offset_align);
        if has < align {
            return Err(EvalError::AlignmentCheckFailed {
                has,
                required: align,
            });
        }
        Ok((size > 0).then_some((alloc, ptr.offset)))
    }

    /// Evaluates the static a global allocation is, if it is one not
    /// evaluated yet.
    fn resolve_global(&mut self, alloc: AllocId) -> EvalResult<()> {
        if self.memory.allocs.contains_key(&alloc) {
            return Ok(());
        }
        if let Some(GlobalAlloc::Static(id)) = self.ev.q.eval.globals.allocs.get(&alloc) {
            let id = *id;
            self.ev.eval_static(id)?;
        }
        Ok(())
    }

    /// The live allocation `alloc`, local or global.
    pub fn allocation(&self, alloc: AllocId) -> EvalResult<&Allocation> {
        if let Some(allocation) = self.memory.allocs.get(&alloc) {
            return Ok(allocation);
        }
        match self.ev.q.eval.globals.allocs.get(&alloc) {
            Some(GlobalAlloc::Memory(allocation)) => {
                if allocation.mutable && !self.can_access_mut_global {
                    return Err(EvalError::ConstAccessesMutGlobal);
                }
                Ok(allocation)
            }
            Some(GlobalAlloc::Function { .. }) => Err(EvalError::DerefFunctionPointer(alloc)),
            Some(GlobalAlloc::Static(_)) => unreachable!("statics are resolved before access"),
            None => Err(EvalError::UseAfterFree(alloc)),
        }
    }

    /// The size, alignment and mutability of live allocation `alloc`; a
    /// static not evaluated yet has its type's.
    pub fn alloc_info(&mut self, alloc: AllocId) -> EvalResult<Option<(u64, u64, bool)>> {
        if let Some(allocation) = self.memory.allocs.get(&alloc) {
            return Ok(Some((
                allocation.size(),
                allocation.align,
                allocation.mutable,
            )));
        }
        Ok(match self.ev.q.eval.globals.allocs.get(&alloc) {
            Some(GlobalAlloc::Memory(allocation)) => {
                Some((allocation.size(), allocation.align, allocation.mutable))
            }
            Some(GlobalAlloc::Function { .. }) => Some((0, 1, false)),
            Some(&GlobalAlloc::Static(id)) => {
                let ty = self.ev.cx.items.static_tys[id];
                let layout = self.layout_of(ty)?;
                Some((layout.size, layout.align, self.ev.cx.hir.statics[id].is_mut))
            }
            None => None,
        })
    }

    /// The allocation `alloc` to write to, which must be local memory
    /// that may be written, through a pointer that may write.
    fn allocation_mut(&mut self, ptr: Pointer) -> EvalResult<&mut Allocation> {
        let provenance = ptr.provenance.expect("checked before");
        let alloc = provenance.alloc;
        if !self.memory.allocs.contains_key(&alloc) {
            return Err(match self.ev.q.eval.globals.allocs.get(&alloc) {
                Some(GlobalAlloc::Memory(allocation)) if allocation.mutable => {
                    EvalError::ModifiedGlobal
                }
                Some(GlobalAlloc::Function { .. }) => EvalError::DerefFunctionPointer(alloc),
                Some(_) => EvalError::WriteToReadOnly(alloc),
                None => EvalError::UseAfterFree(alloc),
            });
        }
        let allocation = self.memory.allocs.get_mut(&alloc).expect("checked above");
        if !allocation.mutable {
            return Err(EvalError::WriteToReadOnly(alloc));
        }
        if provenance.immutable {
            return Err(EvalError::WriteThroughImmutablePointer);
        }
        Ok(allocation)
    }

    /// Reads a scalar of `size` bytes at `ptr`, aligned to `align`.
    pub fn read_scalar_at(&mut self, ptr: Pointer, size: u64, align: u64) -> EvalResult<Scalar> {
        match self.check_access(ptr, size, align)? {
            Some((alloc, offset)) => self.allocation(alloc)?.read_scalar(alloc, offset, size),
            None => Ok(Scalar::from_uint(0, 0)),
        }
    }

    pub fn write_scalar_at(&mut self, ptr: Pointer, scalar: Scalar, align: u64) -> EvalResult<()> {
        if self.check_access(ptr, scalar.size(), align)?.is_some() {
            self.allocation_mut(ptr)?.write_scalar(ptr.offset, scalar)?;
        }
        Ok(())
    }

    pub fn write_uninit_at(&mut self, ptr: Pointer, size: u64, align: u64) -> EvalResult<()> {
        if self.check_access(ptr, size, align)?.is_some() {
            self.allocation_mut(ptr)?.write_uninit(ptr.offset, size)?;
        }
        Ok(())
    }

    /// Copies `size` bytes from `src` to `dest`.
    pub fn copy_bytes(
        &mut self,
        src: Pointer,
        src_align: u64,
        dest: Pointer,
        dest_align: u64,
        size: u64,
    ) -> EvalResult<()> {
        let range: Range = match self.check_access(src, size, src_align)? {
            Some((alloc, offset)) => self.allocation(alloc)?.read_range(offset, size)?,
            None => return Ok(()),
        };
        if self.check_access(dest, size, dest_align)?.is_some() {
            self.allocation_mut(dest)?
                .write_range(dest.offset, &range)?;
        }
        Ok(())
    }
}

/// The element type of an array, slice or `str` (`u8`).
pub fn element_ty(interner: &mut bluing_ty::ty::Interner, ty: Ty) -> Ty {
    match interner.kind(ty) {
        TyKind::Array(element, _) | TyKind::Slice(element) => *element,
        TyKind::Str => interner.intern(TyKind::Uint(bluing_ty::ty::UintTy::U8)),
        other => unreachable!("the elements of {other:?}"),
    }
}
