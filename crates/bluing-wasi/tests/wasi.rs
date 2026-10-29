//! The WASI functions on modules written with Bluing's encoder: writes
//! to stdout and stderr, bad descriptors and buffers, the environment,
//! and exits.

use bluing_codegen::abi::{ValType, WasmSig};
use bluing_codegen::wasm::instr::Instr;
use bluing_codegen::wasm::module::{DataSegment, Export, ExportKind, Function, Import, Module};
use bluing_wasi::{MODULE, Wasi};
use wasmi::{Engine, Linker, Store, Val};

/// A module importing `name` of WASI with `sig`, exporting its memory
/// (with `data` at 0) and `run`, which calls it with `args` and gives
/// its result.
fn module_with(name: &str, sig: WasmSig, args: &[i32], data: Vec<u8>) -> Vec<u8> {
    let mut module = Module::default();
    let results = sig.results.clone();
    let import_ty = module.type_index(sig);
    module.imports.push(Import {
        module: MODULE.to_owned(),
        name: name.to_owned(),
        ty: import_ty,
    });
    let ty = module.type_index(WasmSig {
        params: Vec::new(),
        results,
    });
    let mut body: Vec<Instr> = args.iter().map(|&arg| Instr::I32Const(arg)).collect();
    body.push(Instr::Call(0));
    module.functions.push(Function {
        ty,
        locals: Vec::new(),
        body,
        name: "run".to_owned(),
    });
    module.memory_pages = 1;
    module.data.push(DataSegment {
        offset: 0,
        bytes: data,
    });
    module.exports.push(Export {
        name: "run".to_owned(),
        kind: ExportKind::Func,
        index: 1,
    });
    module.exports.push(Export {
        name: "memory".to_owned(),
        kind: ExportKind::Memory,
        index: 0,
    });
    module.encode()
}

/// Runs `run` of `module` with captured streams: its result or error,
/// and the state.
fn run(
    module: &[u8],
) -> (
    Result<Vec<Val>, wasmi::Error>,
    Wasi,
    wasmi::Instance,
    Store<Wasi>,
) {
    let engine = Engine::default();
    let module = wasmi::Module::new(&engine, module).expect("a valid module");
    let mut store = Store::new(&engine, Wasi::capture());
    let mut linker = Linker::new(&engine);
    bluing_wasi::add_to_linker(&mut linker, |wasi| wasi).expect("defined once");
    let instance = linker
        .instantiate_and_start(&mut store, &module)
        .expect("instantiates");
    let func = instance.get_func(&store, "run").expect("`run`");
    let mut outputs = vec![Val::I32(0); func.ty(&store).results().len()];
    let result = func.call(&mut store, &[], &mut outputs).map(|()| outputs);
    let state = std::mem::replace(store.data_mut(), Wasi::capture());
    (result, state, instance, store)
}

fn i32s(n: usize) -> Vec<ValType> {
    vec![ValType::I32; n]
}

/// Memory with two `ciovec`s at 0 pointing at "hello, " and "world".
fn two_buffers() -> Vec<u8> {
    let mut data = Vec::new();
    for (pointer, len) in [(32u32, 7u32), (39, 5)] {
        data.extend(pointer.to_le_bytes());
        data.extend(len.to_le_bytes());
    }
    data.resize(32, 0);
    data.extend(b"hello, world");
    data
}

fn fd_write_sig() -> WasmSig {
    WasmSig {
        params: i32s(4),
        results: i32s(1),
    }
}

fn written(store: &Store<Wasi>, instance: &wasmi::Instance) -> u32 {
    let memory = instance.get_memory(store, "memory").expect("memory");
    let mut bytes = [0; 4];
    memory.read(store, 16, &mut bytes).expect("in bounds");
    u32::from_le_bytes(bytes)
}

#[test]
fn fd_write_writes_every_buffer() {
    for fd in [1, 2] {
        let module = module_with("fd_write", fd_write_sig(), &[fd, 0, 2, 16], two_buffers());
        let (result, wasi, instance, store) = run(&module);
        let result = result.expect("returns");
        assert!(matches!(result[..], [Val::I32(0)]), "{result:?}");
        let (out, other) = if fd == 1 {
            (&wasi.stdout, &wasi.stderr)
        } else {
            (&wasi.stderr, &wasi.stdout)
        };
        assert_eq!(out.captured(), b"hello, world");
        assert!(other.captured().is_empty());
        assert_eq!(written(&store, &instance), 12);
    }
}

#[test]
fn fd_write_refuses_other_descriptors_and_bad_buffers() {
    // EBADF for a descriptor other than stdout and stderr.
    let module = module_with("fd_write", fd_write_sig(), &[3, 0, 2, 16], two_buffers());
    let (result, wasi, ..) = run(&module);
    assert!(matches!(result.expect("returns")[..], [Val::I32(8)]));
    assert!(wasi.stdout.captured().is_empty());
    // EFAULT for buffers outside memory, writing nothing.
    let mut data = two_buffers();
    data[4..8].copy_from_slice(&0x1_0000u32.to_le_bytes());
    let module = module_with("fd_write", fd_write_sig(), &[1, 0, 2, 16], data);
    let (result, wasi, ..) = run(&module);
    assert!(matches!(result.expect("returns")[..], [Val::I32(21)]));
    assert!(wasi.stdout.captured().is_empty());
}

#[test]
fn the_environment_is_empty() {
    let sig = WasmSig {
        params: i32s(2),
        results: i32s(1),
    };
    let module = module_with("environ_sizes_get", sig.clone(), &[0, 4], vec![0xFF; 8]);
    let (result, _, instance, store) = run(&module);
    assert!(matches!(result.expect("returns")[..], [Val::I32(0)]));
    let memory = instance.get_memory(&store, "memory").expect("memory");
    let mut bytes = [0xFF; 8];
    memory.read(&store, 0, &mut bytes).expect("in bounds");
    assert_eq!(bytes, [0; 8]);
    let module = module_with("environ_get", sig, &[0, 4], Vec::new());
    let (result, ..) = run(&module);
    assert!(matches!(result.expect("returns")[..], [Val::I32(0)]));
}

#[test]
fn proc_exit_ends_the_run_with_its_status() {
    let sig = WasmSig {
        params: i32s(1),
        results: Vec::new(),
    };
    let module = module_with("proc_exit", sig, &[3], Vec::new());
    let (result, ..) = run(&module);
    let error = result.expect_err("exits");
    assert_eq!(bluing_wasi::exit_status(&error), Some(3));
}
