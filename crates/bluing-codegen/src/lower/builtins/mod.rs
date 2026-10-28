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
mod conv;
mod div;
mod fmod;
mod ints;
mod modular;
mod mul;
mod shift;
mod trifecta;

use asm::Asm;

use bluing_ty::ty::FloatTy;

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
    /// `u128 as f32` or `u128 as f64`.
    Floatunti(FloatTy),
    /// `i128 as f32` or `i128 as f64`.
    Floatti(FloatTy),
    /// A float `as u128`, saturating.
    Fixunsti(FloatTy),
    /// A float `as i128`, saturating.
    Fixti(FloatTy),
    /// A float `%`: `libm`'s `fmodf` or `fmod`.
    Fmod(FloatTy),
    /// `fmod`'s `reduction`.
    Reduction(FloatTy),
    /// `reduction`'s `linear_mul_reduction`.
    LinearMulReduction(FloatTy),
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
            Builtin::Floatunti(FloatTy::F32) => "__floatuntisf",
            Builtin::Floatunti(FloatTy::F64) => "__floatuntidf",
            Builtin::Floatti(FloatTy::F32) => "__floattisf",
            Builtin::Floatti(FloatTy::F64) => "__floattidf",
            Builtin::Fixunsti(FloatTy::F32) => "__fixunssfti",
            Builtin::Fixunsti(FloatTy::F64) => "__fixunsdfti",
            Builtin::Fixti(FloatTy::F32) => "__fixsfti",
            Builtin::Fixti(FloatTy::F64) => "__fixdfti",
            Builtin::Fmod(FloatTy::F32) => "fmodf",
            Builtin::Fmod(FloatTy::F64) => "fmod",
            // Rust functions of `libm`, not symbols.
            Builtin::Reduction(FloatTy::F32) => "fmod::reduction::<f32>",
            Builtin::Reduction(FloatTy::F64) => "fmod::reduction::<f64>",
            Builtin::LinearMulReduction(FloatTy::F32) => "linear_mul_reduction::<u32>",
            Builtin::LinearMulReduction(FloatTy::F64) => "linear_mul_reduction::<u64>",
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
            Builtin::Floatunti(ty) | Builtin::Floatti(ty) => WasmSig {
                params: vec![I64, I64],
                results: vec![float_val(ty)],
            },
            Builtin::Fixunsti(ty) | Builtin::Fixti(ty) => WasmSig {
                params: vec![float_val(ty)],
                results: vec![I64, I64],
            },
            Builtin::Fmod(ty) => WasmSig {
                params: vec![float_val(ty), float_val(ty)],
                results: vec![float_val(ty)],
            },
            // `(x: U, e: u32, y: U) -> U`
            Builtin::Reduction(ty) | Builtin::LinearMulReduction(ty) => {
                let int = if ty == FloatTy::F64 { I64 } else { I32 };
                WasmSig {
                    params: vec![int, I32, int],
                    results: vec![int],
                }
            }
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
            Builtin::Floatunti(ty) => conv::int_to_float(&mut asm, ty, false),
            Builtin::Floatti(ty) => conv::int_to_float(&mut asm, ty, true),
            Builtin::Fixunsti(ty) => conv::float_to_int(&mut asm, ty, false),
            Builtin::Fixti(ty) => conv::float_to_int(&mut asm, ty, true),
            Builtin::Fmod(ty) => fmod::fmod(&mut asm, ty),
            Builtin::Reduction(ty) => fmod::reduction(&mut asm, ty),
            Builtin::LinearMulReduction(ty) => modular::linear_mul_reduction(&mut asm, ty),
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

fn float_val(ty: FloatTy) -> ValType {
    match ty {
        FloatTy::F32 => ValType::F32,
        FloatTy::F64 => ValType::F64,
    }
}
