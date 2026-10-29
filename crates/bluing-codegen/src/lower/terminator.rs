//! Terminators: what a block does before control goes where the
//! stackifier's items say. A switch's comparisons end the block's code,
//! before its `if` or as its table's branches; a call, an assertion, a
//! drop or a return is code of its own.

use bluing_hir::DefId;
use bluing_hir::Name;
use bluing_mir::mir::{BasicBlock, Operand, RETURN_PLACE, SwitchTargets, TerminatorKind};
use bluing_mir::mono::instance::{self, InstanceDef};
use bluing_ty::layout::{Integer, Primitive};
use bluing_ty::ty::TyKind;

use super::Unsupported;
use super::analyze::layout_of;
use super::function::{FunctionCx, LocalRef, scalars_of};
use super::operand::extend;
use crate::abi::{PassMode, ValType, fn_abi_of_instance};
use crate::stackify::Item;
use crate::wasm::instr::{BlockType, Instr};
use crate::wasm::num::Num;

/// A table of more entries than this many per value branches by
/// comparisons instead.
const TABLE_SPREAD: i128 = 4;

impl FunctionCx<'_, '_, '_> {
    pub fn lower_terminator(
        &mut self,
        block: BasicBlock,
        next: Option<&Item>,
    ) -> Result<(), Unsupported> {
        let terminator = self.body.block(block).terminator();
        match &terminator.kind {
            TerminatorKind::Goto { .. } => {}
            TerminatorKind::SwitchInt { discr, targets } => match next {
                Some(Item::If) => {
                    let (value, _) = targets.values[0];
                    self.push_equals(discr, value)?;
                }
                Some(Item::Table { values, otherwise }) => {
                    self.branch_table(discr, targets, values, *otherwise)?;
                }
                // To one block: what it switches on does not matter.
                _ => {}
            },
            TerminatorKind::Return => {
                if self.fn_abi.ret.mode != PassMode::Ignore {
                    match self.locals[RETURN_PLACE.index()].clone() {
                        LocalRef::Operand { scalars, .. } => {
                            for &index in scalars.iter().flatten() {
                                self.code.push(Instr::LocalGet(index));
                            }
                        }
                        LocalRef::Place(place) => self.load(&place),
                        LocalRef::Zst | LocalRef::Unused => {
                            unreachable!("a result passed directly has a value")
                        }
                    }
                }
                self.push_epilogue();
                self.code.push(Instr::Return);
            }
            TerminatorKind::Unreachable => self.code.push(Instr::Unreachable),
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } => {
                self.lower_call(func, args)?;
                // The result's values, popped into the destination.
                if let Some(place) = self.memory_place(destination)? {
                    if !place.layout.is_zst() {
                        self.store(&place);
                    }
                } else if let Some(local) = destination.as_local()
                    && let LocalRef::Operand { scalars, .. } = self.locals[local.index()].clone()
                {
                    self.set_scalars(&scalars);
                }
                if target.is_none() {
                    self.code.push(Instr::Unreachable);
                }
            }
            // A panic aborts, as rustc's do under `panic=abort`.
            TerminatorKind::Assert { cond, expected, .. } => {
                self.push_operand(cond)?;
                if *expected {
                    self.code.push(Instr::Num(Num::I32Eqz));
                }
                self.code
                    .extend([Instr::If(BlockType::Empty), Instr::Unreachable, Instr::End]);
            }
            TerminatorKind::Drop { place, .. } => {
                let ty = place
                    .ty(&self.body.local_decls, &mut self.ev.cx.interner)
                    .ty;
                let ty = instance::monomorphize(self.ev, ty, self.substs);
                // A type without a destructor has no drop glue (rustc's
                // `DropGlue(_, None)`).
                if self.ev.env.needs_drop(self.ev.cx, self.ev.q, ty) {
                    return Err(Unsupported::new("drop glue"));
                }
            }
            TerminatorKind::UnwindResume
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. } => {
                unreachable!(
                    "runtime MIR under `panic=abort` has no `{:?}`",
                    terminator.kind
                )
            }
        }
        Ok(())
    }

    /// Calls `func` with `args`, leaving its result's values.
    fn lower_call(&mut self, func: &Operand, args: &[Operand]) -> Result<(), Unsupported> {
        let ty = func.ty(&self.body.local_decls, &mut self.ev.cx.interner);
        let ty = instance::monomorphize(self.ev, ty, self.substs);
        let (callable, substs) = match *self.ev.cx.interner.kind(ty) {
            TyKind::FnDef(callable, substs) => (callable, substs),
            TyKind::FnPtr(sig) => return self.lower_indirect_call(func, sig, args),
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
        self.push_args(&abi, args)?;
        self.code.push(Instr::Call(self.functions.index(callee)));
        Ok(())
    }

    /// Pushes whether `discr` is `value` (bits of its type).
    fn push_equals(&mut self, discr: &Operand, value: u128) -> Result<(), Unsupported> {
        let primitive = self.discr_primitive(discr);
        match primitive {
            Primitive::Int(Integer::I64, _) => {
                self.push_operand(discr)?;
                if value == 0 {
                    self.code.push(Instr::Num(Num::I64Eqz));
                } else {
                    self.code.push(Instr::I64Const(value as u64 as i64));
                    self.code.push(Instr::Num(Num::I64Eq));
                }
            }
            Primitive::Int(Integer::I128, _) => {
                // Both halves equal.
                let halves = [self.new_local(ValType::I64), self.new_local(ValType::I64)];
                self.push_operand(discr)?;
                self.code.push(Instr::LocalSet(halves[1]));
                self.code.push(Instr::LocalSet(halves[0]));
                for (half, bits) in halves.into_iter().zip([value as u64, (value >> 64) as u64]) {
                    self.code.push(Instr::LocalGet(half));
                    self.code.push(Instr::I64Const(bits as i64));
                    self.code.push(Instr::Num(Num::I64Eq));
                }
                self.code.push(Instr::Num(Num::I32And));
            }
            _ => {
                self.push_operand(discr)?;
                let value = extend(primitive, value) as i32;
                if value == 0 {
                    self.code.push(Instr::Num(Num::I32Eqz));
                } else {
                    self.code.push(Instr::I32Const(value));
                    self.code.push(Instr::Num(Num::I32Eq));
                }
            }
        }
        Ok(())
    }

    /// Branches to the label at `depths[i]` when `discr` is the `i`th of
    /// `targets`' values, else to `otherwise`: by `br_table` when the
    /// values are close together in an `i32`, else by comparing with each.
    fn branch_table(
        &mut self,
        discr: &Operand,
        targets: &SwitchTargets,
        depths: &[u32],
        otherwise: u32,
    ) -> Result<(), Unsupported> {
        let primitive = self.discr_primitive(discr);
        let is_i32 = !matches!(primitive, Primitive::Int(Integer::I64 | Integer::I128, _));
        if is_i32 {
            let values: Vec<i128> = (targets.values.iter())
                .map(|&(bits, _)| i128::from(extend(primitive, bits) as i32))
                .collect();
            let min = *values.iter().min().expect("a table has values");
            let max = *values.iter().max().expect("a table has values");
            let len = max - min + 1;
            if len <= TABLE_SPREAD * values.len() as i128 {
                let mut table = vec![otherwise; len as usize];
                for (&value, &depth) in values.iter().zip(depths) {
                    table[(value - min) as usize] = depth;
                }
                self.push_operand(discr)?;
                if min != 0 {
                    // Below the minimum wraps to an index past the table.
                    self.code.push(Instr::I32Const(min as i32));
                    self.code.push(Instr::Num(Num::I32Sub));
                }
                self.code.push(Instr::BrTable(table, otherwise));
                return Ok(());
            }
        }
        for (&(value, _), &depth) in targets.values.iter().zip(depths) {
            self.push_equals(discr, value)?;
            self.code.push(Instr::BrIf(depth));
        }
        self.code.push(Instr::Br(otherwise));
        Ok(())
    }

    /// The primitive a switch's operand is (an integer, `bool` or `char`).
    fn discr_primitive(&mut self, discr: &Operand) -> Primitive {
        let ty = discr.ty(&self.body.local_decls, &mut self.ev.cx.interner);
        let layout = layout_of(self.ev, ty, self.substs);
        let [scalar] = scalars_of(&layout)[..] else {
            unreachable!("a switch is on a scalar")
        };
        scalar.primitive()
    }
}
