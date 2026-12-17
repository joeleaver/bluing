//! An executable's `_start`, the entry of a WASI command: rustc's entry
//! wrapper (`maybe_create_entry_wrapper`), which calls `std`'s
//! `lang_start::<T>` with `main` as a function pointer, no arguments
//! (`argc` 0, `argv` null, as WASI's `args_get` waits for `std::env`)
//! and rustc's default `sigpipe` (0, which wasm ignores); what
//! `lang_start` returns is dropped, since it has ended the process itself
//! unless `main` succeeded (wasi-libc's `_start` does that after the
//! wrapper returns; Bluing has no libc).

use bluing_mir::interpret::Evaluator;
use bluing_mir::mono::collector::Entry;

use super::Functions;
use crate::abi::{PassMode, ValType, WasmSig, fn_abi_of_instance};
use crate::wasm::instr::Instr;
use crate::wasm::module::{Function, Module};

/// The name WASI calls a command's entry by.
pub const START: &str = "_start";

/// The body of `_start` for `entry`, its type added to `module`; `main`
/// gets a table slot in `functions`, for the pointer to it.
pub fn start_function(
    ev: &mut Evaluator<'_, '_>,
    functions: &mut Functions,
    module: &mut Module,
    entry: Entry,
) -> Function {
    let abi = fn_abi_of_instance(ev, entry.start).expect("`lang_start`'s ABI lays out");
    let main = functions.table_slot(entry.main);
    // `main`, `argc`, `argv`, `sigpipe`: each a scalar in an `i32`.
    let values = [main as i32, 0, 0, 0];
    assert_eq!(abi.args.len(), values.len(), "`lang_start`'s parameters");
    let mut body = Vec::new();
    for (arg, value) in abi.args.iter().zip(values) {
        assert!(
            matches!(arg.mode, PassMode::Direct { .. }) && arg.vals() == [ValType::I32],
            "`lang_start` takes scalars"
        );
        body.push(Instr::I32Const(value));
    }
    body.push(Instr::Call(functions.index(entry.start)));
    for _ in abi.ret.vals() {
        body.push(Instr::Drop);
    }
    let ty = module.type_index(WasmSig {
        params: Vec::new(),
        results: Vec::new(),
    });
    Function {
        ty,
        locals: Vec::new(),
        body,
        name: START.to_owned(),
    }
}
