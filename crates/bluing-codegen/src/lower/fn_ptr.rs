//! Function pointers: a function made a pointer is its slot in the
//! module's table ([`Functions::table_slot`](super::Functions::table_slot)),
//! as rustc's wasm32 code makes it the function's table index; a call
//! through one is `call_indirect` with the pointer type's signature.
//! Comparing them compares slots (`rvalue.rs`).

use bluing_mir::interpret::{AllocId, Evaluator, GlobalAlloc};
use bluing_mir::mir::{Operand, Place};
use bluing_mir::mono::instance::{self, InstanceDef};
use bluing_ty::ty::{CallableId, FnSig, Substs, TyKind};

use super::function::FunctionCx;
use super::{Functions, Unsupported};
use crate::abi::fn_abi_of_fn_ptr;
use crate::wasm::instr::Instr;

/// The table slot of `callable` with `substs` (monomorphic), as the
/// collector resolved it when it was made a pointer.
fn slot_of(
    ev: &mut Evaluator<'_, '_>,
    functions: &mut Functions,
    callable: CallableId,
    substs: Substs,
) -> u32 {
    let Ok(instance) = instance::resolve(ev, callable, substs) else {
        unreachable!("collection resolved the functions made pointers")
    };
    assert!(
        !matches!(instance.def, InstanceDef::Intrinsic(_)),
        "an intrinsic is not made a pointer"
    );
    functions.table_slot(instance)
}

/// The table slot of the function a pointer to `alloc` points to, if
/// `alloc` is a function's.
pub(super) fn function_slot(
    ev: &mut Evaluator<'_, '_>,
    functions: &mut Functions,
    alloc: AllocId,
) -> Option<u32> {
    match ev.q.eval.globals.allocs.get(&alloc) {
        Some(&GlobalAlloc::Function { callable, substs }) => {
            Some(slot_of(ev, functions, callable, substs))
        }
        _ => None,
    }
}

impl FunctionCx<'_, '_, '_> {
    /// Pushes the function item `operand` made a pointer
    /// (`PointerCoercion::ReifyFnPointer`).
    pub(super) fn push_reified(&mut self, operand: &Operand) -> Result<(), Unsupported> {
        let ty = self.operand_ty(operand);
        let TyKind::FnDef(callable, substs) = *self.ev.cx.interner.kind(ty) else {
            unreachable!("reifying what is not a function item")
        };
        let slot = slot_of(self.ev, self.functions, callable, substs);
        self.code.push(Instr::I32Const(slot as i32));
        Ok(())
    }

    /// Calls the function pointer `func`, of signature `sig`, with `args`,
    /// its result going to `destination`.
    pub(super) fn lower_indirect_call(
        &mut self,
        func: &Operand,
        sig: FnSig,
        args: &[Operand],
        destination: &Place,
    ) -> Result<(), Unsupported> {
        let abi = fn_abi_of_fn_ptr(self.ev, sig).expect("collected functions' ABIs lay out");
        let ty = self.module.type_index(abi.wasm_sig());
        self.lower_call_with(&abi, args, destination, |fx| {
            fx.push_operand(func)?;
            fx.code.push(Instr::CallIndirect(ty));
            Ok(())
        })
    }
}
