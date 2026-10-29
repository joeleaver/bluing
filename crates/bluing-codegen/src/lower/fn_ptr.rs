//! Function pointers: a function made a pointer is its slot in the
//! module's table ([`Functions::table_slot`](super::Functions::table_slot)),
//! as rustc's wasm32 code makes it the function's table index; a call
//! through one is `call_indirect` with the pointer type's signature.
//! Comparing them compares slots (`rvalue.rs`).

use bluing_mir::interpret::{AllocId, GlobalAlloc};
use bluing_mir::mir::Operand;
use bluing_mir::mono::instance::{self, InstanceDef};
use bluing_ty::ty::{CallableId, FnSig, Substs, TyKind};

use super::Unsupported;
use super::function::FunctionCx;
use crate::abi::{FnAbi, PassMode, fn_abi_of_fn_ptr};
use crate::wasm::instr::Instr;

impl FunctionCx<'_, '_, '_> {
    /// The table slot of `callable` with `substs` (monomorphic), as the
    /// collector resolved it when it was made a pointer.
    fn slot_of(&mut self, callable: CallableId, substs: Substs) -> u32 {
        let Ok(instance) = instance::resolve(self.ev, callable, substs) else {
            unreachable!("collection resolved the functions made pointers")
        };
        assert!(
            !matches!(instance.def, InstanceDef::Intrinsic(_)),
            "an intrinsic is not made a pointer"
        );
        self.functions.table_slot(instance)
    }

    /// Pushes the function item `operand` made a pointer
    /// (`PointerCoercion::ReifyFnPointer`).
    pub(super) fn push_reified(&mut self, operand: &Operand) -> Result<(), Unsupported> {
        let ty = self.operand_ty(operand);
        let TyKind::FnDef(callable, substs) = *self.ev.cx.interner.kind(ty) else {
            unreachable!("reifying what is not a function item")
        };
        let slot = self.slot_of(callable, substs);
        self.code.push(Instr::I32Const(slot as i32));
        Ok(())
    }

    /// The table slot of the function a constant's pointer to `alloc`
    /// points to, if `alloc` is a function's.
    pub(super) fn function_slot(&mut self, alloc: AllocId) -> Option<u32> {
        match self.ev.q.eval.globals.allocs.get(&alloc) {
            Some(&GlobalAlloc::Function { callable, substs }) => {
                Some(self.slot_of(callable, substs))
            }
            _ => None,
        }
    }

    /// Calls the function pointer `func`, of signature `sig`, with `args`,
    /// leaving its result's values.
    pub(super) fn lower_indirect_call(
        &mut self,
        func: &Operand,
        sig: FnSig,
        args: &[Operand],
    ) -> Result<(), Unsupported> {
        let abi = fn_abi_of_fn_ptr(self.ev, sig).expect("collected functions' ABIs lay out");
        self.push_args(&abi, args)?;
        self.push_operand(func)?;
        let ty = self.module.type_index(abi.wasm_sig());
        self.code.push(Instr::CallIndirect(ty));
        Ok(())
    }

    /// Pushes `args` as `abi` passes them.
    pub(super) fn push_args(&mut self, abi: &FnAbi, args: &[Operand]) -> Result<(), Unsupported> {
        if abi.ret.mode == PassMode::Indirect {
            return Err(Unsupported::new("results passed by pointer"));
        }
        for (arg, arg_abi) in args.iter().zip(&abi.args) {
            match arg_abi.mode {
                PassMode::Ignore => {}
                PassMode::Direct { .. } | PassMode::Pair => self.push_operand(arg)?,
                PassMode::Cast { .. } | PassMode::Indirect => {
                    return Err(Unsupported::new("arguments passed by pointer or cast"));
                }
            }
        }
        Ok(())
    }
}
