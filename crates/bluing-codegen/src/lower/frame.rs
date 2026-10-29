//! A function's frame on the shadow stack: a slot for each local that
//! needs a place in memory, in the order of the locals, each aligned. The
//! prologue moves `__stack_pointer` down past the frame, which starts at
//! the new stack pointer; every return moves it back. The stack pointer
//! stays aligned to 16, as rustc keeps it on wasm32.

use std::rc::Rc;

use bluing_ty::layout::Layout;
use bluing_ty::layout::abi::align_to;
use bluing_ty::ty::Ty;

use super::function::{FunctionCx, LocalRef};
use super::place::PlaceRef;
use crate::abi::ValType;
use crate::wasm::instr::Instr;
use crate::wasm::num::Num;

/// The `__stack_pointer` global's index.
pub const STACK_POINTER: u32 = 0;

/// The stack pointer's alignment.
const STACK_ALIGN: u64 = 16;

/// The frame of a function with locals in memory.
pub(super) struct Frame {
    /// The wasm local holding the stack pointer on entry, to restore.
    saved: u32,
}

impl FunctionCx<'_, '_, '_> {
    /// Places the locals that need memory (`memory`: each one's index,
    /// type and layout) in a frame, writing the prologue, and gives their
    /// places.
    pub fn allocate_frame(&mut self, memory: &[(usize, Ty, Rc<Layout>)]) -> Vec<(usize, LocalRef)> {
        if memory.is_empty() {
            return Vec::new();
        }
        let mut size = 0;
        let mut offsets = Vec::new();
        for (_, _, layout) in memory {
            let offset = align_to(size, layout.align);
            offsets.push(offset);
            size = offset + layout.size;
        }
        assert!(
            memory
                .iter()
                .all(|(_, _, layout)| layout.align <= STACK_ALIGN),
            "no type is aligned past the stack"
        );
        let size = align_to(size, STACK_ALIGN);
        let saved = self.new_local(ValType::I32);
        let base = self.new_local(ValType::I32);
        self.code.extend([
            Instr::GlobalGet(STACK_POINTER),
            Instr::LocalTee(saved),
            Instr::I32Const(i32::try_from(size).expect("a frame fits wasm32")),
            Instr::Num(Num::I32Sub),
            Instr::LocalTee(base),
            Instr::GlobalSet(STACK_POINTER),
        ]);
        self.frame = Some(Frame { saved });
        (memory.iter().zip(offsets))
            .map(|((index, ty, layout), offset)| {
                let place = PlaceRef {
                    base,
                    offset,
                    ty: *ty,
                    align: layout.align,
                    layout: layout.clone(),
                };
                (*index, LocalRef::Place(place))
            })
            .collect()
    }

    /// Restores the stack pointer, before a return.
    pub fn push_epilogue(&mut self) {
        if let Some(frame) = &self.frame {
            self.code.extend([
                Instr::LocalGet(frame.saved),
                Instr::GlobalSet(STACK_POINTER),
            ]);
        }
    }
}
