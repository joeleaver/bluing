//! The compiler's own functions: ports of the routines rustc's wasm32 code
//! calls where wasm has no instruction, from `compiler-builtins` (and, for
//! float `%`, `libm`) at the commit Bluing follows. Each file names the
//! source it ports; a port keeps the source's cases and their order.
//!
//! A builtin is written into the module when code first calls one
//! ([`Functions::builtin`](super::Functions::builtin)). It takes and gives
//! values as Bluing's ABI passes them: a 128-bit integer as two `i64`s,
//! the low half first.

mod asm;
mod div;
mod mul;
mod shift;
mod trifecta;

use asm::Asm;

use super::Functions;
use crate::abi::{ValType, WasmSig};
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
    /// `i128 * i128`, wrapping.
    Multi3,
    /// `i128 * i128`, wrapping, and whether it overflowed.
    Muloti4,
    /// `u128 / u128` and `u128 % u128`, the divisor not zero.
    U128DivRem,
    /// `u128 / u128`.
    Udivti3,
    /// `u128 % u128`.
    Umodti3,
    /// `i128 / i128`.
    Divti3,
    /// `i128 % i128`.
    Modti3,
}

impl Builtin {
    /// Its symbol in `compiler-builtins`.
    pub fn name(self) -> &'static str {
        match self {
            Builtin::Ashlti3 => "__ashlti3",
            Builtin::Ashrti3 => "__ashrti3",
            Builtin::Lshrti3 => "__lshrti3",
            Builtin::Multi3 => "__multi3",
            Builtin::Muloti4 => "__muloti4",
            // A Rust function of `compiler-builtins`, not a symbol.
            Builtin::U128DivRem => "u128_div_rem",
            Builtin::Udivti3 => "__udivti3",
            Builtin::Umodti3 => "__umodti3",
            Builtin::Divti3 => "__divti3",
            Builtin::Modti3 => "__modti3",
        }
    }

    fn sig(self) -> WasmSig {
        use ValType::{I32, I64};
        match self {
            Builtin::Ashlti3 | Builtin::Ashrti3 | Builtin::Lshrti3 => WasmSig {
                params: vec![I64, I64, I32],
                results: vec![I64, I64],
            },
            Builtin::Multi3
            | Builtin::Udivti3
            | Builtin::Umodti3
            | Builtin::Divti3
            | Builtin::Modti3 => WasmSig {
                params: vec![I64, I64, I64, I64],
                results: vec![I64, I64],
            },
            Builtin::Muloti4 => WasmSig {
                params: vec![I64, I64, I64, I64],
                results: vec![I64, I64, I32],
            },
            Builtin::U128DivRem => WasmSig {
                params: vec![I64, I64, I64, I64],
                results: vec![I64, I64, I64, I64],
            },
        }
    }

    /// Its function, with its type added to `module`.
    /// Its function, with its type added to `module`; the builtins it
    /// calls are added to `functions`.
    pub(super) fn function(self, functions: &mut Functions, module: &mut Module) -> Function {
        let sig = self.sig();
        let mut asm = Asm::new(functions, &sig);
        match self {
            Builtin::Ashlti3 => shift::ashl(&mut asm),
            Builtin::Ashrti3 => shift::ashr(&mut asm),
            Builtin::Lshrti3 => shift::lshr(&mut asm),
            Builtin::Multi3 => mul::multi3(&mut asm),
            Builtin::Muloti4 => mul::muloti4(&mut asm),
            Builtin::U128DivRem => trifecta::u128_div_rem(&mut asm),
            Builtin::Udivti3 => div::udivti3(&mut asm),
            Builtin::Umodti3 => div::umodti3(&mut asm),
            Builtin::Divti3 => div::signed(&mut asm, Builtin::Udivti3),
            Builtin::Modti3 => div::signed(&mut asm, Builtin::Umodti3),
        }
        let Asm { locals, code, .. } = asm;
        Function {
            ty: module.type_index(sig),
            locals,
            body: code,
            name: self.name().to_owned(),
        }
    }
}
