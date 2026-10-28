//! The compiler's own functions: ports of the routines rustc's wasm32 code
//! calls where wasm has no instruction, from `compiler-builtins` (and, for
//! float `%`, `libm`) at the commit Bluing follows. Each file names the
//! source it ports; a port keeps the source's cases and their order.
//!
//! A builtin is written into the module when code first calls one
//! ([`Functions::builtin`](super::Functions::builtin)). It takes and gives
//! values as Bluing's ABI passes them: a 128-bit integer as two `i64`s,
//! the low half first.

mod shift;

use crate::abi::{ValType, WasmSig};
use crate::wasm::instr::Instr;
use crate::wasm::module::{Function, Module};

/// A routine of `compiler-builtins` or `libm`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    /// `u128 << u32`, the amount below 128.
    Ashlti3,
    /// `i128 >> u32`, arithmetic.
    Ashrti3,
    /// `u128 >> u32`, logical.
    Lshrti3,
}

impl Builtin {
    /// Its symbol in `compiler-builtins`.
    pub fn name(self) -> &'static str {
        match self {
            Builtin::Ashlti3 => "__ashlti3",
            Builtin::Ashrti3 => "__ashrti3",
            Builtin::Lshrti3 => "__lshrti3",
        }
    }

    fn sig(self) -> WasmSig {
        use ValType::{I32, I64};
        match self {
            Builtin::Ashlti3 | Builtin::Ashrti3 | Builtin::Lshrti3 => WasmSig {
                params: vec![I64, I64, I32],
                results: vec![I64, I64],
            },
        }
    }

    /// Its function, with its type added to `module`.
    pub(super) fn function(self, module: &mut Module) -> Function {
        let sig = self.sig();
        let mut asm = Asm::default();
        match self {
            Builtin::Ashlti3 => shift::ashl(&mut asm),
            Builtin::Ashrti3 => shift::ashr(&mut asm),
            Builtin::Lshrti3 => shift::lshr(&mut asm),
        }
        Function {
            ty: module.type_index(sig),
            locals: asm.locals,
            body: asm.code,
            name: self.name().to_owned(),
        }
    }
}

/// A builtin's code as it is written: its locals after the parameters, and
/// its instructions (without the final `end`).
#[derive(Default)]
struct Asm {
    locals: Vec<ValType>,
    code: Vec<Instr>,
}

impl Asm {
    fn push(&mut self, code: impl IntoIterator<Item = Instr>) {
        self.code.extend(code);
    }
}
