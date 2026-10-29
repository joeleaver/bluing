//! Calls: the arguments passed as the callee's ABI says, and the result
//! taken to the call's destination, as rustc's `codegen_call_terminator`
//! does (`make_return_dest`, `codegen_argument`, `store_return`). A value
//! in memory passed by pointer is the caller's: a place moved is passed
//! as it is, a place copied is copied to a slot of the frame first. A
//! result passed by pointer is written to the destination's place, or to
//! a slot an operand destination is then loaded from.

use bluing_hir::{DefId, Name};
use bluing_mir::interpret::{ConstOperand, GlobalAlloc};
use bluing_mir::mir::{Constant, Operand, Place};
use bluing_mir::mono::instance::{self, InstanceDef};
use bluing_ty::ty::{Ty, TyKind};

use super::Unsupported;
use super::function::{FunctionCx, LocalRef};
use super::place::PlaceRef;
use crate::abi::{FnAbi, PassMode, ValType, fn_abi_of_instance};
use crate::wasm::instr::Instr;

/// Where a call's result goes once it returns (rustc's `ReturnDest`).
enum ReturnDest {
    /// Nowhere more: there is none, or the callee wrote it.
    Nothing,
    /// Its values, popped into a place in memory.
    Store(PlaceRef),
    /// Its values, popped into an operand local's wasm locals.
    Operand(Vec<Vec<u32>>),
    /// Written by the callee to a slot, loaded into an operand local's
    /// wasm locals.
    IndirectOperand(PlaceRef, Vec<Vec<u32>>),
    /// An integer a value in memory is passed as, stored into its place.
    Cast(PlaceRef, u64),
}

impl FunctionCx<'_, '_, '_> {
    /// Calls `func` with `args`, its result going to `destination`.
    pub(super) fn lower_call(
        &mut self,
        func: &Operand,
        args: &[Operand],
        destination: &Place,
    ) -> Result<(), Unsupported> {
        let ty = self.operand_ty(func);
        let (callable, substs) = match *self.ev.cx.interner.kind(ty) {
            TyKind::FnDef(callable, substs) => (callable, substs),
            TyKind::FnPtr(sig) => return self.lower_indirect_call(func, sig, args, destination),
            _ => unreachable!("a call of what is not a function"),
        };
        let Ok(callee) = instance::resolve(self.ev, callable, substs) else {
            unreachable!("collection resolved the calls of the code it collected")
        };
        if let InstanceDef::Intrinsic(id) = callee.def {
            if self.ev.cx.hir.lang_items.get(&Name::new("panic")) == Some(&DefId::Fn(id)) {
                // It cannot return: what follows is `unreachable`.
                return Ok(());
            }
            let name = self.ev.cx.hir.functions[id].name.to_string();
            return Err(Unsupported(format!("the intrinsic `{name}`")));
        }
        let abi = fn_abi_of_instance(self.ev, callee).expect("collected functions' ABIs lay out");
        let index = self.functions.index(callee);
        self.lower_call_with(&abi, args, destination, |fx| {
            fx.code.push(Instr::Call(index));
            Ok(())
        })
    }

    /// A call of a function of ABI `abi` with `args`, its result going to
    /// `destination`; `call` calls it once the arguments are pushed.
    pub(super) fn lower_call_with(
        &mut self,
        abi: &FnAbi,
        args: &[Operand],
        destination: &Place,
        call: impl FnOnce(&mut Self) -> Result<(), Unsupported>,
    ) -> Result<(), Unsupported> {
        // The return pointer is the first argument.
        let dest = self.return_dest(abi, destination)?;
        for (arg, arg_abi) in args.iter().zip(&abi.args) {
            match arg_abi.mode {
                PassMode::Ignore => {}
                PassMode::Direct { .. } | PassMode::Pair => self.push_operand(arg)?,
                PassMode::Indirect => self.push_by_pointer(arg)?,
                PassMode::Cast { size } => {
                    let place = self.memory_operand(arg)?;
                    self.load_cast(&place, size);
                }
            }
        }
        call(self)?;
        match dest {
            ReturnDest::Nothing => {}
            ReturnDest::Store(place) => self.store(&place),
            ReturnDest::Operand(scalars) => self.set_scalars(&scalars),
            ReturnDest::IndirectOperand(slot, scalars) => {
                self.load(&slot);
                self.set_scalars(&scalars);
            }
            ReturnDest::Cast(place, size) => self.store_cast(&place, size),
        }
        Ok(())
    }

    /// Where the result of a call of ABI `abi` goes to reach
    /// `destination`, pushing the return pointer if it has one.
    fn return_dest(&mut self, abi: &FnAbi, destination: &Place) -> Result<ReturnDest, Unsupported> {
        let place = self.memory_place(destination)?;
        Ok(match (abi.ret.mode, place) {
            (PassMode::Ignore, _) => ReturnDest::Nothing,
            (PassMode::Indirect, Some(place)) => {
                assert!(
                    place.align >= place.layout.align,
                    "a result is written where it is aligned"
                );
                self.push_address(&place);
                ReturnDest::Nothing
            }
            (PassMode::Indirect, None) => {
                let scalars = self.operand_destination(destination);
                let ty = self.place_ty(destination);
                let slot = self.slot(ty, abi.ret.layout.clone());
                self.push_address(&slot);
                ReturnDest::IndirectOperand(slot, scalars)
            }
            (PassMode::Direct { .. } | PassMode::Pair, Some(place)) => ReturnDest::Store(place),
            (PassMode::Direct { .. } | PassMode::Pair, None) => {
                ReturnDest::Operand(self.operand_destination(destination))
            }
            (PassMode::Cast { size }, Some(place)) => ReturnDest::Cast(place, size),
            (PassMode::Cast { .. }, None) => {
                unreachable!("a value passed as an integer is in memory")
            }
        })
    }

    /// The monomorphic type of `place`.
    fn place_ty(&mut self, place: &Place) -> Ty {
        let ty = place
            .ty(&self.body.local_decls, &mut self.ev.cx.interner)
            .ty;
        instance::monomorphize(self.ev, ty, self.substs)
    }

    /// The wasm locals of `destination`, an operand local.
    fn operand_destination(&mut self, destination: &Place) -> Vec<Vec<u32>> {
        let local = (destination.as_local()).expect("an operand local is assigned whole");
        match &self.locals[local.index()] {
            LocalRef::Operand { scalars, .. } => scalars.clone(),
            other => unreachable!("a call's result with data goes to {other:?}"),
        }
    }

    /// The place in memory of `operand`, a value in memory.
    pub(super) fn memory_operand(&mut self, operand: &Operand) -> Result<PlaceRef, Unsupported> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => {
                Ok((self.memory_place(place)?).expect("a value in memory has a place"))
            }
            Operand::Constant(constant) => Ok(self.constant_place(constant)),
        }
    }

    /// The place in global memory of `constant`, a value in memory.
    fn constant_place(&mut self, constant: &Constant) -> PlaceRef {
        let value = (self.ev.eval_mir_constant(constant, self.substs))
            .expect("collection evaluated the constants of the code it collected");
        let ConstOperand::Memory(alloc) = value else {
            unreachable!("a constant of a layout in memory is in memory")
        };
        let globals = &self.ev.q.eval.globals;
        let Some(GlobalAlloc::Memory(memory)) = globals.allocs.get(&alloc) else {
            unreachable!("a constant's memory is evaluated")
        };
        let align = memory.align;
        let address = self.memory.address(globals, alloc);
        let base = self.new_local(ValType::I32);
        self.code.push(Instr::I32Const(address as i32));
        self.code.push(Instr::LocalSet(base));
        let ty = instance::monomorphize(self.ev, constant.ty, self.substs);
        let layout = super::analyze::layout_of(self.ev, ty, self.substs);
        PlaceRef {
            meta: None,
            base,
            offset: 0,
            ty,
            align,
            layout,
        }
    }

    /// Pushes a pointer to the caller's copy of `operand`, a value in
    /// memory: a place moved is passed itself, any other is copied to a
    /// slot first, which the callee owns.
    fn push_by_pointer(&mut self, operand: &Operand) -> Result<(), Unsupported> {
        let place = self.memory_operand(operand)?;
        assert!(
            place.align >= place.layout.align,
            "a value passed by pointer is aligned"
        );
        if let Operand::Move(_) = operand {
            self.push_address(&place);
        } else {
            let slot = self.slot(place.ty, place.layout.clone());
            self.copy(&slot, &place);
            self.push_address(&slot);
        }
        Ok(())
    }
}
