//! `blu run`: runs an executable's module on wasmi with the WASI
//! functions of `bluing-wasi`, writing to this process's own stdout and
//! stderr (DESIGN.md, "Hosts"). The script's exit status is `blu`'s, as
//! the operating system keeps it (its low 8 bits on Unix); a trap ends
//! `blu` with status 134, as `wasmtime` and a native `panic=abort`
//! program (SIGABRT) do.

use std::process::ExitCode;

use bluing_wasi::Wasi;
use wasmi::{Engine, Linker, Module, Store, TrapCode};

/// `blu`'s status when the script traps.
const TRAP_STATUS: u8 = 134;

/// Runs `module`, built from the script at `root`, to its end.
pub fn run(root: &str, module: &[u8]) -> ExitCode {
    let engine = Engine::default();
    let failed = |err: &dyn std::fmt::Display| {
        eprintln!("blu: cannot run {root}: {err}");
        ExitCode::from(2)
    };
    let module = match Module::new(&engine, module) {
        Ok(module) => module,
        Err(err) => return failed(&err),
    };
    let mut store = Store::new(&engine, Wasi::inherit());
    let mut linker = Linker::<Wasi>::new(&engine);
    if let Err(err) = bluing_wasi::add_to_linker(&mut linker, |wasi| wasi) {
        return failed(&err);
    }
    let instance = match linker.instantiate_and_start(&mut store, &module) {
        Ok(instance) => instance,
        Err(err) => return failed(&err),
    };
    let start = match instance.get_typed_func::<(), ()>(&store, bluing::START) {
        Ok(start) => start,
        Err(err) => return failed(&err),
    };
    let Err(error) = start.call(&mut store, ()) else {
        return ExitCode::SUCCESS;
    };
    if let Some(status) = bluing_wasi::exit_status(&error) {
        // Truncated as an operating system keeps a status.
        return ExitCode::from(status as u8);
    }
    match error.as_trap_code() {
        Some(TrapCode::UnreachableCodeReached) => {
            eprintln!("blu: {root} panicked or aborted");
        }
        Some(code) => eprintln!("blu: {root} trapped: {code}"),
        None => return failed(&error),
    }
    ExitCode::from(TRAP_STATUS)
}
