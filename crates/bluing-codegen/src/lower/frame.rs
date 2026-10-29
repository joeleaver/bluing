//! A function's frame on the shadow stack: a slot for each local that
//! needs a place in memory, in the order of the locals, then the slots
//! calls need (an argument's copy, a result written through a pointer
//! for an operand local), as rustc's allocas, each aligned. The prologue
//! moves `__stack_pointer` down past the frame, which starts at the new
//! stack pointer; every return moves it back. The frame's size is known
//! once the body is lowered, so the prologue and the epilogues are placed
//! then. The stack pointer stays aligned to 16, as rustc keeps it on
//! wasm32.

use std::rc::Rc;

use bluing_ty::layout::Layout;
use bluing_ty::layout::abi::align_to;
use bluing_ty::ty::Ty;

use super::function::FunctionCx;
use super::place::PlaceRef;
use crate::abi::ValType;
use crate::wasm::instr::Instr;
use crate::wasm::num::Num;

/// The `__stack_pointer` global's index.
pub const STACK_POINTER: u32 = 0;

/// The stack pointer's alignment.
const STACK_ALIGN: u64 = 16;

/// The frame of a function with values in memory.
pub(super) struct Frame {
    /// The wasm local holding the stack pointer on entry, to restore.
    saved: u32,
    /// The wasm local holding the frame's address.
    base: u32,
    /// The bytes its slots take so far.
    size: u64,
}

impl FunctionCx<'_, '_, '_> {
    /// A new slot of the frame, for a value of `ty` (monomorphic) and
    /// `layout`.
    pub fn slot(&mut self, ty: Ty, layout: Rc<Layout>) -> PlaceRef {
        assert!(
            layout.align <= STACK_ALIGN,
            "no type is aligned past the stack"
        );
        if self.frame.is_none() {
            let saved = self.new_local(ValType::I32);
            let base = self.new_local(ValType::I32);
            self.frame = Some(Frame {
                saved,
                base,
                size: 0,
            });
        }
        let frame = self.frame.as_mut().expect("the frame is made above");
        let offset = align_to(frame.size, layout.align);
        frame.size = offset + layout.size;
        PlaceRef {
            meta: None,
            base: frame.base,
            offset,
            ty,
            align: layout.align,
            layout,
        }
    }

    /// Returns, restoring the stack pointer first if there is a frame
    /// (known at the end: [`Self::place_frame`]).
    pub fn push_return(&mut self) {
        self.returns.push(self.code.len());
        self.code.push(Instr::Return);
    }

    /// Writes the frame's prologue first and its epilogue before each
    /// return, if the function has a frame.
    pub fn place_frame(&mut self) {
        let Some(frame) = &self.frame else {
            return;
        };
        let size = align_to(frame.size, STACK_ALIGN);
        let mut code = vec![
            Instr::GlobalGet(STACK_POINTER),
            Instr::LocalTee(frame.saved),
            Instr::I32Const(i32::try_from(size).expect("a frame fits wasm32")),
            Instr::Num(Num::I32Sub),
            Instr::LocalTee(frame.base),
            Instr::GlobalSet(STACK_POINTER),
        ];
        let mut returns = self.returns.iter().copied().peekable();
        for (index, instr) in std::mem::take(&mut self.code).into_iter().enumerate() {
            if returns.next_if_eq(&index).is_some() {
                code.extend([
                    Instr::LocalGet(frame.saved),
                    Instr::GlobalSet(STACK_POINTER),
                ]);
            }
            code.push(instr);
        }
        assert!(returns.next().is_none(), "every return is in the code");
        self.code = code;
    }
}
