//! Casts, as rustc's `interpret/cast.rs`: between integers and floats
//! (float to integer saturates, NaN gives 0 and a NaN result is the
//! preferred NaN), between pointers, from function items to function
//! pointers, and unsizing (`&[T; N]` to `&[T]`). The coercions borrow
//! checking alone tells apart (`*mut T` to `*const T`, a pointer to an
//! array to one to its element) keep the pointer, as rustc's MIR after
//! borrow checking has them as `PtrToPtr` casts.

use bluing_ty::ty::{AdtId, Const, FloatTy, Ty, TyKind};

use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::operand::Op;
use super::operator::{preferred_nan_f32, preferred_nan_f64};
use super::place::Place;
use super::util::{mask, sign_extend};
use super::value::{Immediate, Pointer, Provenance, Scalar};
use crate::mir::{CastKind, PointerCoercion};

impl Interp<'_, '_, '_> {
    /// Writes `src` cast to `ty` (by `kind`) to `dest`.
    pub fn cast(&mut self, src: &Op, kind: CastKind, ty: Ty, dest: &Place) -> EvalResult<()> {
        match kind {
            CastKind::PointerCoercion(PointerCoercion::Unsize, _) => self.unsize(src, ty, dest),
            CastKind::IntToInt
            | CastKind::IntToFloat
            | CastKind::FloatToInt
            | CastKind::FloatToFloat => {
                let result = self.numeric_cast(src, kind, ty)?;
                self.write_scalar(result, dest)
            }
            CastKind::PtrToPtr
            | CastKind::FnPtrToPtr
            | CastKind::PointerCoercion(
                PointerCoercion::MutToConstPointer
                | PointerCoercion::ArrayToPointer
                | PointerCoercion::UnsafeFnPointer,
                _,
            ) => {
                let imm = self.read_immediate(src)?;
                let size = self.layout_of(ty)?.size;
                let imm = if size == src.layout().size {
                    imm
                } else {
                    // A wide pointer to a thin one keeps its data pointer.
                    match imm {
                        Immediate::ScalarPair(data, _) => Immediate::Scalar(data),
                        Immediate::Uninit => return Err(EvalError::UninitData),
                        Immediate::Scalar(_) => unreachable!("a thin pointer is not made thinner"),
                    }
                };
                self.write_immediate(imm, dest)
            }
            CastKind::PointerExposeProvenance => {
                let scalar = self.read_scalar(src)?;
                if let Scalar::Ptr(_) = scalar {
                    return Err(EvalError::ExposePointer);
                }
                let value = self.int_like_value(scalar, src.ty())?;
                let result = self.int_to(value, src.ty(), ty)?;
                self.write_scalar(result, dest)
            }
            CastKind::PointerWithExposedProvenance => {
                let scalar = self.read_scalar(src)?;
                let value = self.int_like_value(scalar, src.ty())?;
                let usize = self.ev.cx.interner.usize();
                let addr = self.int_to(value, src.ty(), usize)?;
                let addr = self.scalar_to_u64(addr)?;
                self.write_scalar(Scalar::from_pointer(Pointer::from_addr(addr)), dest)
            }
            CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _) => {
                let TyKind::FnDef(callable, substs) = *self.ev.cx.interner.kind(src.ty()) else {
                    unreachable!("reifying what is not a function item")
                };
                let alloc = self.ev.q.eval.globals.function_alloc(callable, substs);
                let ptr = Pointer::new(Provenance::new(alloc), 0);
                self.write_scalar(Scalar::Ptr(ptr), dest)
            }
        }
    }

    /// `src`, an integer, `bool`, `char` or float, cast to the number type
    /// `ty` (by `kind`, one of the numeric casts).
    pub fn numeric_cast(&mut self, src: &Op, kind: CastKind, ty: Ty) -> EvalResult<Scalar> {
        let scalar = self.read_scalar(src)?;
        match kind {
            CastKind::IntToInt | CastKind::IntToFloat => {
                let value = self.int_like_value(scalar, src.ty())?;
                self.int_to(value, src.ty(), ty)
            }
            CastKind::FloatToInt | CastKind::FloatToFloat => {
                let bits = self.scalar_to_bits(scalar)?;
                let value = match self.ev.cx.interner.kind(src.ty()) {
                    TyKind::Float(FloatTy::F32) => f64::from(f32::from_bits(bits as u32)),
                    TyKind::Float(FloatTy::F64) => f64::from_bits(bits as u64),
                    other => unreachable!("a float cast from {other:?}"),
                };
                self.float_to(value, ty)
            }
            other => unreachable!("{other:?} is not a numeric cast"),
        }
    }

    /// The integer value of an integer, `bool`, `char` or address:
    /// sign-extended if its type is signed.
    fn int_like_value(&mut self, scalar: Scalar, ty: Ty) -> EvalResult<u128> {
        let bits = self.scalar_to_bits(scalar)?;
        Ok(match *self.ev.cx.interner.kind(ty) {
            TyKind::Int(_) => sign_extend(bits, scalar.size()) as u128,
            TyKind::Bool if bits > 1 => return Err(EvalError::InvalidBool(bits as u8)),
            TyKind::Char if char::from_u32(bits as u32).is_none() => {
                return Err(EvalError::InvalidChar(bits as u32));
            }
            _ => bits,
        })
    }

    /// `value`, of integer-like type `from`, as a value of `to`.
    fn int_to(&mut self, value: u128, from: Ty, to: Ty) -> EvalResult<Scalar> {
        let signed = matches!(self.ev.cx.interner.kind(from), TyKind::Int(_));
        Ok(match *self.ev.cx.interner.kind(to) {
            TyKind::Int(_) | TyKind::Uint(_) => {
                let size = self.layout_of(to)?.size;
                Scalar::from_uint(value & mask(size), size)
            }
            // Rounded to the nearest float, ties to even, as rustc's soft
            // floats and Rust's own conversions do.
            TyKind::Float(FloatTy::F32) => {
                let float = if signed {
                    value as i128 as f32
                } else {
                    value as f32
                };
                Scalar::from_uint(u128::from(float.to_bits()), 4)
            }
            TyKind::Float(FloatTy::F64) => {
                let float = if signed {
                    value as i128 as f64
                } else {
                    value as f64
                };
                Scalar::from_uint(u128::from(float.to_bits()), 8)
            }
            TyKind::Char => Scalar::from_uint(u128::from(value as u8), 4),
            ref other => unreachable!("an integer cast to {other:?}"),
        })
    }

    /// The float `value` (exactly an `f64`) as a value of `to`.
    fn float_to(&mut self, value: f64, to: Ty) -> EvalResult<Scalar> {
        Ok(match *self.ev.cx.interner.kind(to) {
            // Saturating, and NaN gives 0.
            TyKind::Int(_) => {
                let size = self.layout_of(to)?.size;
                let max = (mask(size) >> 1) as i128;
                let int = (value as i128).clamp(-max - 1, max);
                Scalar::from_int(int, size)
            }
            TyKind::Uint(_) => {
                let size = self.layout_of(to)?.size;
                let int = (value as u128).min(mask(size));
                Scalar::from_uint(int, size)
            }
            TyKind::Float(FloatTy::F32) => {
                let float = preferred_nan_f32(value as f32);
                Scalar::from_uint(u128::from(float.to_bits()), 4)
            }
            TyKind::Float(FloatTy::F64) => {
                let float = preferred_nan_f64(value);
                Scalar::from_uint(u128::from(float.to_bits()), 8)
            }
            ref other => unreachable!("a float cast to {other:?}"),
        })
    }

    /// Writes the pointer `src` to a sized pointee as one to the unsized
    /// `ty`'s pointee: with the array's length as the slice's.
    fn unsize(&mut self, src: &Op, ty: Ty, dest: &Place) -> EvalResult<()> {
        let pointee = |interner: &bluing_ty::ty::Interner, ty: Ty| match interner.kind(ty) {
            TyKind::Ref(_, pointee, _) | TyKind::RawPtr(pointee, _) => *pointee,
            other => unreachable!("unsizing {other:?}"),
        };
        let source = pointee(&self.ev.cx.interner, src.ty());
        let target = pointee(&self.ev.cx.interner, ty);
        let (source, target) = self.lockstep_tails(source, target);
        let len = match self.ev.cx.interner.kind(source) {
            TyKind::Array(_, len) => *len,
            other => unreachable!("unsizing a pointer to {other:?}"),
        };
        debug_assert!(matches!(self.ev.cx.interner.kind(target), TyKind::Slice(_)));
        let len = match len {
            Const::Value(len) => len,
            other => self.monomorphize_const(other)?,
        };
        let ptr = self.read_scalar(src)?;
        let imm = Immediate::ScalarPair(ptr, Scalar::from_uint(len, 4));
        self.write_immediate(imm, dest)
    }

    /// The last fields of `source` and `target` while both are the same
    /// struct: where one is sized and the other not.
    fn lockstep_tails(&mut self, mut source: Ty, mut target: Ty) -> (Ty, Ty) {
        loop {
            let (a, b) = (
                self.ev.cx.interner.kind(source).clone(),
                self.ev.cx.interner.kind(target).clone(),
            );
            match (a, b) {
                (
                    TyKind::Adt(AdtId::Struct(a), a_substs),
                    TyKind::Adt(AdtId::Struct(b), b_substs),
                ) if a == b => {
                    let owner = bluing_hir::resolve::FieldOwner::Struct(a);
                    let Some(last) =
                        bluing_typeck::field_count(self.ev.cx.hir, owner).checked_sub(1)
                    else {
                        return (source, target);
                    };
                    source = self
                        .ev
                        .env
                        .field_ty(self.ev.cx, self.ev.q, owner, last, a_substs);
                    target = self
                        .ev
                        .env
                        .field_ty(self.ev.cx, self.ev.q, owner, last, b_substs);
                }
                _ => return (source, target),
            }
        }
    }
}
