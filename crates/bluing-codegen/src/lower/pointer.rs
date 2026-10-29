//! Pointers as values: casts between pointers (and to and from
//! addresses), and their metadata. A thin pointer is an address (a
//! function pointer, a table slot: `fn_ptr.rs`), held in an `i32`, which
//! every cast between thin pointers and integers keeps, as rustc's do on
//! wasm32: the provenance it adds or exposes is the interpreter's
//! concern, not the code's. Wide pointers (an address and its metadata)
//! come with slices (step 5.5).

use bluing_mir::mir::{CastKind, Operand, PointerCoercion};
use bluing_ty::layout::BackendRepr;
use bluing_ty::ty::Ty;

use super::Unsupported;
use super::analyze::layout_of;
use super::function::FunctionCx;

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
                Err(Unsupported::new("wide pointers"))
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
                if !self.is_thin(source) || !self.is_thin(target) {
                    return Err(Unsupported::new("wide pointers"));
                }
                self.push_operand(operand)
            }
            CastKind::IntToInt
            | CastKind::IntToFloat
            | CastKind::FloatToInt
            | CastKind::FloatToFloat => unreachable!("`{kind:?}` is not a pointer cast"),
        }
    }

    /// `PtrMetadata(operand)`: a thin pointer's is `()`, nothing.
    pub(super) fn push_ptr_metadata(&mut self, operand: &Operand) -> Result<(), Unsupported> {
        let ty = self.operand_ty(operand);
        if !self.is_thin(ty) {
            return Err(Unsupported::new("wide pointers"));
        }
        Ok(())
    }
}
