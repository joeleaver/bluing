//! Pointers as values: casts between pointers (and to and from
//! addresses), unsizing, their metadata, and comparisons of wide ones. A
//! thin pointer is an address (a function pointer, a table slot:
//! `fn_ptr.rs`), held in an `i32`, which every cast between thin pointers
//! and integers keeps, as rustc's do on wasm32: the provenance it adds or
//! exposes is the interpreter's concern, not the code's. A wide pointer
//! is an address and its metadata, a slice's or `str`'s length; a cast
//! to a thin pointer keeps the address (rustc's `codegen_rvalue_operand`
//! for `PtrToPtr`), and unsizing a pointer to an array gives its length
//! (`unsize_ptr`).

use bluing_mir::mir::{BinOp, CastKind, Operand, PointerCoercion};
use bluing_ty::layout::{BackendRepr, FieldsShape};
use bluing_ty::ty::{Ty, TyKind};

use super::Unsupported;
use super::analyze::layout_of;
use super::function::FunctionCx;
use crate::abi::ValType;
use crate::wasm::instr::Instr;
use crate::wasm::num::Num;

impl FunctionCx<'_, '_, '_> {
    /// Whether values of `ty` are one scalar: a thin pointer, if a pointer.
    fn is_thin(&mut self, ty: Ty) -> bool {
        let layout = layout_of(self.ev, ty, self.substs);
        matches!(layout.backend_repr, BackendRepr::Scalar(_))
    }

    /// A cast of `operand` to `target` (monomorphic) by a pointer `kind`.
    pub(super) fn push_pointer_cast(
        &mut self,
        kind: CastKind,
        operand: &Operand,
        target: Ty,
    ) -> Result<(), Unsupported> {
        match kind {
            CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _) => {
                self.push_reified(operand)
            }
            CastKind::PointerCoercion(PointerCoercion::Unsize, _) => {
                self.push_operand(operand)?;
                let source = self.operand_ty(operand);
                let len = self.unsized_len(source, target);
                self.code.push(Instr::I32Const(len as i32));
                Ok(())
            }
            // A safe function pointer made `unsafe`, `*mut T` made
            // `*const T`, a pointer to an array made one to its first
            // element, a pointer to another type, a function pointer to a
            // raw pointer, an address exposed or a pointer made of one:
            // the same address.
            CastKind::PointerCoercion(
                PointerCoercion::UnsafeFnPointer
                | PointerCoercion::MutToConstPointer
                | PointerCoercion::ArrayToPointer,
                _,
            )
            | CastKind::PtrToPtr
            | CastKind::FnPtrToPtr
            | CastKind::PointerExposeProvenance
            | CastKind::PointerWithExposedProvenance => {
                let source = self.operand_ty(operand);
                self.push_operand(operand)?;
                match (self.is_thin(source), self.is_thin(target)) {
                    (true, true) | (false, false) => {}
                    // The address, without the metadata.
                    (false, true) => self.code.push(Instr::Drop),
                    (true, false) => unreachable!("a thin pointer is not cast to a wide one"),
                }
                Ok(())
            }
            CastKind::IntToInt
            | CastKind::IntToFloat
            | CastKind::FloatToInt
            | CastKind::FloatToFloat => unreachable!("`{kind:?}` is not a pointer cast"),
        }
    }

    /// `PtrMetadata(operand)`: a thin pointer's is `()`, nothing; a wide
    /// one's, its second value.
    pub(super) fn push_ptr_metadata(&mut self, operand: &Operand) -> Result<(), Unsupported> {
        let ty = self.operand_ty(operand);
        if self.is_thin(ty) {
            return Ok(());
        }
        self.push_operand(operand)?;
        let meta = self.new_local(ValType::I32);
        self.code
            .extend([Instr::LocalSet(meta), Instr::Drop, Instr::LocalGet(meta)]);
        Ok(())
    }

    /// The length of the array a pointer of type `source` points to,
    /// unsized to one of type `target` (rustc's `unsized_info`): the
    /// array behind the two pointee types' last fields.
    fn unsized_len(&mut self, source: Ty, target: Ty) -> u64 {
        let pointee = |fx: &Self, ty: Ty| match *fx.ev.cx.interner.kind(ty) {
            TyKind::Ref(_, pointee, _) | TyKind::RawPtr(pointee, _) => pointee,
            ref other => unreachable!("unsizing {other:?}"),
        };
        let (source, target) = (pointee(self, source), pointee(self, target));
        let (source, target) = self.ev.lockstep_tails(source, target);
        assert!(
            matches!(self.ev.cx.interner.kind(target), TyKind::Slice(_)),
            "an array is unsized to a slice"
        );
        match layout_of(self.ev, source, self.substs).fields {
            FieldsShape::Array { count, .. } => count,
            ref other => unreachable!("unsizing {other:?}, not an array"),
        }
    }

    /// Pushes `lhs op rhs` for wide pointers (rustc's
    /// `codegen_wide_ptr_binop`): equal when both addresses and metadata
    /// are, ordered by address, then by metadata.
    pub(super) fn push_wide_ptr_binary(
        &mut self,
        op: BinOp,
        lhs: &Operand,
        rhs: &Operand,
    ) -> Result<(), Unsupported> {
        let pop = |fx: &mut Self, operand: &Operand| -> Result<[u32; 2], Unsupported> {
            fx.push_operand(operand)?;
            let (address, meta) = (fx.new_local(ValType::I32), fx.new_local(ValType::I32));
            fx.code
                .extend([Instr::LocalSet(meta), Instr::LocalSet(address)]);
            Ok([address, meta])
        };
        let [la, lm] = pop(self, lhs)?;
        let [ra, rm] = pop(self, rhs)?;
        let get = Instr::LocalGet;
        let compare = |num| [get(la), get(ra), Instr::Num(num)];
        let compare_meta = |num| [get(lm), get(rm), Instr::Num(num)];
        match op {
            BinOp::Eq => {
                self.code.extend(compare(Num::I32Eq));
                self.code.extend(compare_meta(Num::I32Eq));
                self.code.push(Instr::Num(Num::I32And));
            }
            BinOp::Ne => {
                self.code.extend(compare(Num::I32Ne));
                self.code.extend(compare_meta(Num::I32Ne));
                self.code.push(Instr::Num(Num::I32Or));
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let (ordering, strict) = match op {
                    BinOp::Lt => (Num::I32LtU, Num::I32LtU),
                    BinOp::Le => (Num::I32LeU, Num::I32LtU),
                    BinOp::Gt => (Num::I32GtU, Num::I32GtU),
                    _ => (Num::I32GeU, Num::I32GtU),
                };
                // `a.0 strict b.0 || (a.0 == b.0 && a.1 op b.1)`
                self.code.extend(compare(strict));
                self.code.extend(compare(Num::I32Eq));
                self.code.extend(compare_meta(ordering));
                self.code.push(Instr::Num(Num::I32And));
                self.code.push(Instr::Num(Num::I32Or));
            }
            _ => unreachable!("wide pointers are compared, not `{op:?}`"),
        }
        Ok(())
    }
}
