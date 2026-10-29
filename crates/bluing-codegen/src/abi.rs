//! How functions take their arguments and give their results, as rustc's
//! `fn_abi_of_instance` decides on wasm32 for the Rust ABI
//! (`rustc_ty_utils/src/abi.rs`, `rustc_target/src/callconv/mod.rs`'s
//! `adjust_for_rust_abi`) and for the C ABI of the functions `std`
//! imports (`callconv/wasm.rs`), and the wasm signature that makes
//! (Bluing's own: rustc leaves it to LLVM).

use std::rc::Rc;

use bluing_mir::interpret::Evaluator;
use bluing_mir::mono::instance::{self, Instance, InstanceDef};
use bluing_ty::layout::{BackendRepr, Integer, Layout, LayoutError, Primitive, Scalar};
use bluing_ty::ty::{Abi, CallableId, FloatTy, FnSig, Mutability, Region, Ty, TyKind};

/// How one argument or the result is passed (rustc's `PassMode`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PassMode {
    /// Not at all: a value without data.
    Ignore,
    /// As the scalar it is; `zext` for a `bool`, extended with zeros.
    Direct { zext: bool },
    /// As its two scalars.
    Pair,
    /// An aggregate of at most a pointer's size, as an integer of its size.
    Cast { size: u64 },
    /// By a pointer to it: the caller's copy for an argument, the place to
    /// write for the result.
    Indirect,
}

#[derive(Clone, Debug)]
pub struct ArgAbi {
    pub layout: Rc<Layout>,
    pub mode: PassMode,
}

/// An instance's arguments and result (rustc's `FnAbi`).
#[derive(Clone, Debug)]
pub struct FnAbi {
    pub args: Vec<ArgAbi>,
    pub ret: ArgAbi,
}

/// The size of a pointer on wasm32.
const POINTER_SIZE: u64 = 4;

/// The ABI of `instance`: its signature's types laid out, then adjusted
/// for the Rust ABI.
pub fn fn_abi_of_instance(
    ev: &mut Evaluator<'_, '_>,
    instance: Instance,
) -> Result<FnAbi, LayoutError> {
    let (inputs, output) = match instance.def {
        InstanceDef::Item(callable) => ev.env.callable_sig(ev.cx, ev.q, callable, instance.substs),
        InstanceDef::CloneShim(_, self_ty) => {
            let self_ref =
                ev.cx
                    .interner
                    .intern(TyKind::Ref(Region::Erased, self_ty, Mutability::Not));
            (vec![self_ref], self_ty)
        }
        InstanceDef::Intrinsic(id) => {
            let callable = bluing_ty::ty::CallableId::Fn(id);
            ev.env.callable_sig(ev.cx, ev.q, callable, instance.substs)
        }
    };
    let output = instance::monomorphize(ev, output, instance.substs);
    let inputs: Vec<Ty> = (inputs.into_iter())
        .map(|ty| instance::monomorphize(ev, ty, instance.substs))
        .collect();
    let abi = match instance.def {
        InstanceDef::Item(CallableId::Fn(id)) => ev.cx.items.fn_sigs[id].abi,
        _ => Abi::Rust,
    };
    fn_abi_of_sig(ev, &inputs, output, abi)
}

/// The ABI of calls through a function pointer of signature `sig`, whose
/// types are monomorphic (rustc's `fn_abi_of_fn_ptr`; for the Rust ABI,
/// an instance of that signature has the same).
pub fn fn_abi_of_fn_ptr(ev: &mut Evaluator<'_, '_>, sig: FnSig) -> Result<FnAbi, LayoutError> {
    let (inputs, output) = ev.cx.interner.sig_parts(sig);
    let inputs = inputs.to_vec();
    fn_abi_of_sig(ev, &inputs, output, sig.abi)
}

/// The ABI of a signature's monomorphic types: laid out, then adjusted
/// for its calling convention.
fn fn_abi_of_sig(
    ev: &mut Evaluator<'_, '_>,
    inputs: &[Ty],
    output: Ty,
    abi: Abi,
) -> Result<FnAbi, LayoutError> {
    // The result first, as rustc lays them out.
    let ret = arg_of(ev, output)?;
    let args = (inputs.iter())
        .map(|&ty| arg_of(ev, ty))
        .collect::<Result<_, _>>()?;
    let mut fn_abi = FnAbi { args, ret };
    match abi {
        Abi::Rust => adjust_for_rust_abi(&mut fn_abi),
        Abi::C => compute_c_abi_info(&mut fn_abi),
    }
    Ok(fn_abi)
}

fn arg_of(ev: &mut Evaluator<'_, '_>, ty: Ty) -> Result<ArgAbi, LayoutError> {
    let layout = ev.env.layout_of(ev.cx, ev.q, ty)?;
    Ok(ArgAbi::new(layout))
}

impl ArgAbi {
    /// rustc's `ArgAbi::new`, with the attributes the wasm signature needs
    /// (`arg_attrs_for_rust_scalar`: a `bool` is extended with zeros).
    pub fn new(layout: Rc<Layout>) -> ArgAbi {
        let mode = match layout.backend_repr {
            _ if layout.is_zst() => PassMode::Ignore,
            BackendRepr::Scalar(scalar) => PassMode::Direct {
                zext: is_bool(scalar),
            },
            BackendRepr::ScalarPair(..) => PassMode::Pair,
            BackendRepr::Memory { .. } => PassMode::Indirect,
        };
        ArgAbi { layout, mode }
    }
}

pub(crate) fn is_bool(scalar: Scalar) -> bool {
    let range = scalar.valid_range();
    matches!(
        scalar,
        Scalar::Initialized {
            value: Primitive::Int(Integer::I8, false),
            ..
        }
    ) && range.start == 0
        && range.end == 1
}

/// rustc's `adjust_for_rust_abi` for wasm32 (no target-specific part): a
/// result bigger than two pointers goes through a return pointer, and an
/// aggregate in memory no bigger than a pointer is passed as an integer.
fn adjust_for_rust_abi(fn_abi: &mut FnAbi) {
    let args = fn_abi.args.iter_mut().map(|arg| (false, arg));
    for (is_return, arg) in args.chain(std::iter::once((true, &mut fn_abi.ret))) {
        if matches!(arg.mode, PassMode::Ignore | PassMode::Cast { .. }) {
            continue;
        }
        if is_return && arg.layout.size > POINTER_SIZE * 2 {
            arg.mode = PassMode::Indirect;
            continue;
        }
        if let BackendRepr::Memory { sized } = arg.layout.backend_repr {
            assert_eq!(arg.mode, PassMode::Indirect);
            if sized && arg.layout.size <= POINTER_SIZE {
                arg.mode = PassMode::Cast {
                    size: arg.layout.size,
                };
            }
        }
    }
}

/// rustc's wasm `compute_abi_info` (`callconv/wasm.rs`), for the types
/// the functions `std` imports have (collecting signatures allows only
/// scalars, `()` and `!`, as WASI's functions have): zero-sized ones are
/// ignored, integers are extended to 32 bits (as Bluing keeps narrow ones
/// anyway), and a 128-bit integer result goes through a return pointer.
/// Aggregates, which the C ABI passes by pointer unless they wrap one
/// scalar, wait for an import that needs them.
fn compute_c_abi_info(fn_abi: &mut FnAbi) {
    let args = fn_abi.args.iter_mut().map(|arg| (false, arg));
    for (is_return, arg) in args.chain(std::iter::once((true, &mut fn_abi.ret))) {
        if arg.mode == PassMode::Ignore {
            continue;
        }
        let BackendRepr::Scalar(scalar) = arg.layout.backend_repr else {
            unreachable!("imports take and give scalars")
        };
        if is_return && matches!(scalar.primitive(), Primitive::Int(Integer::I128, _)) {
            arg.mode = PassMode::Indirect;
        }
    }
}

/// A wasm value type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ValType {
    I32,
    I64,
    F32,
    F64,
}

/// A function's wasm signature.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WasmSig {
    pub params: Vec<ValType>,
    pub results: Vec<ValType>,
}

/// The wasm values a primitive is: integers up to 32 bits in an `i32`, a
/// 128-bit one as two `i64`s, low half first.
pub fn primitive_vals(primitive: Primitive) -> Vec<ValType> {
    match primitive {
        Primitive::Int(Integer::I8 | Integer::I16 | Integer::I32, _) | Primitive::Pointer => {
            vec![ValType::I32]
        }
        Primitive::Int(Integer::I64, _) => vec![ValType::I64],
        Primitive::Int(Integer::I128, _) => vec![ValType::I64, ValType::I64],
        Primitive::Float(FloatTy::F32) => vec![ValType::F32],
        Primitive::Float(FloatTy::F64) => vec![ValType::F64],
    }
}

impl ArgAbi {
    /// The wasm values this argument or result is passed as.
    pub fn vals(&self) -> Vec<ValType> {
        match (self.mode, &self.layout.backend_repr) {
            (PassMode::Ignore, _) => Vec::new(),
            (PassMode::Direct { .. }, BackendRepr::Scalar(scalar)) => {
                primitive_vals(scalar.primitive())
            }
            (PassMode::Pair, BackendRepr::ScalarPair(a, b)) => {
                let mut vals = primitive_vals(a.primitive());
                vals.extend(primitive_vals(b.primitive()));
                vals
            }
            (PassMode::Cast { .. } | PassMode::Indirect, _) => vec![ValType::I32],
            (mode, repr) => unreachable!("{mode:?} for {repr:?}"),
        }
    }
}

impl FnAbi {
    /// The wasm signature: a result passed indirectly is a pointer taken
    /// first; a pair or 128-bit integer is two results (multi-value).
    pub fn wasm_sig(&self) -> WasmSig {
        let mut params = Vec::new();
        let results = match self.ret.mode {
            PassMode::Indirect => {
                params.push(ValType::I32);
                Vec::new()
            }
            _ => self.ret.vals(),
        };
        for arg in &self.args {
            params.extend(arg.vals());
        }
        WasmSig { params, results }
    }
}
