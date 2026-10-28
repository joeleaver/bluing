//! Runs functions as Bluing and rustc compile them, and compares what they
//! give. Each program in `tests/run` has lines `// run: f(1, true)`
//! naming an exported function and its arguments (literals of its
//! parameters' types). Bluing's module exports the function by its path;
//! rustc compiles the same file as a `cdylib` for wasm32 with a generated
//! `#[no_mangle]` wrapper that calls it. Both run on `wasmi`, and the
//! results (or traps) must agree.
//!
//! The two modules' ABIs agree only for scalars (rustc returns a pair
//! through a pointer, Bluing as two results), so a function called from
//! here takes and gives integers, floats, `bool`s, `char`s or `()`; a
//! program reduces anything else to those itself. A float argument is
//! anything `str::parse` reads (`inf` and `NaN` among them); float results
//! compare by their bits, but NaNs, whose sign and payload Rust leaves
//! unspecified, are all alike.

mod support;

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::process::Command;

use bluing_codegen::abi::{PassMode, fn_abi_of_instance};
use bluing_codegen::lower::{codegen_module, exported_functions};
use bluing_mir::mono::Reachability;
use bluing_mir::mono::collector::collect;
use bluing_mir::mono::instance::InstanceDef;
use wasmi::{Config, Engine, F32, F64, Linker, Module, Store, TrapCode, Val};

/// How much a call may run: far more than any program here needs.
const FUEL: u64 = 10_000_000;

/// A function called from here: its parameters' and result's types, as
/// Rust writes them.
#[derive(Clone, Debug)]
struct Signature {
    params: Vec<String>,
    result: String,
}

/// A call a program asks for.
struct Run {
    path: String,
    args: Vec<String>,
}

#[test]
fn functions_run_as_rustcs() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/run");
    let mut programs: Vec<_> = fs::read_dir(&dir)
        .expect("read tests/run")
        .map(|entry| entry.expect("read an entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "blu"))
        .collect();
    programs.sort();
    assert!(!programs.is_empty());
    let mut failures = Vec::new();
    for program in programs {
        let name = program
            .file_stem()
            .expect("a name")
            .to_string_lossy()
            .into_owned();
        let text = fs::read_to_string(&program).expect("read the program");
        let runs = runs_of(&text);
        assert!(!runs.is_empty(), "{name} names functions to run");
        let (bluing, signatures) = compile_with_bluing(&text);
        let rustc = compile_with_rustc(&name, &text, &runs, &signatures);
        for run in &runs {
            let signature = &signatures[&run.path];
            let ours = call(&bluing, &run.path, &run.args, signature, true);
            let theirs = call(
                &rustc,
                &wrapper_name(&run.path),
                &run.args,
                signature,
                false,
            );
            if ours != theirs {
                failures.push(format!(
                    "{name}: {}({}): Bluing gives {ours}, rustc {theirs}",
                    run.path,
                    run.args.join(", ")
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

fn runs_of(text: &str) -> Vec<Run> {
    text.lines()
        .filter_map(|line| line.strip_prefix("// run: "))
        .map(|call| {
            let (path, args) = call.split_once('(').expect("a call");
            let args = args.strip_suffix(')').expect("a call");
            let args = (args.split(',').map(str::trim))
                .filter(|arg| !arg.is_empty())
                .map(str::to_owned)
                .collect();
            Run {
                path: path.trim().to_owned(),
                args,
            }
        })
        .collect()
}

/// Bluing's module of the program, and the signatures of the functions it
/// exports.
fn compile_with_bluing(text: &str) -> (Vec<u8>, BTreeMap<String, Signature>) {
    support::with_evaluator(text, |ev, _, script| {
        let reachability = Reachability::compute(ev, script);
        ev.q.build_other_crates();
        let mono = collect(ev, &[(script, &reachability)]);
        assert!(mono.diagnostics.is_empty(), "{:?}", mono.diagnostics);
        let exports = exported_functions(ev, &mono, script, &reachability);
        let module = codegen_module(ev, &mono, &exports).expect("the program is lowered");
        let mut signatures = BTreeMap::new();
        for (name, instance) in &exports {
            let InstanceDef::Item(callable) = instance.def else {
                unreachable!("exports are functions")
            };
            let abi = fn_abi_of_instance(ev, *instance).expect("the ABI lays out");
            let scalar =
                |mode: PassMode| matches!(mode, PassMode::Direct { .. } | PassMode::Ignore);
            if !abi.args.iter().all(|arg| scalar(arg.mode)) || !scalar(abi.ret.mode) {
                continue;
            }
            let (inputs, output) = ev.env.callable_sig(ev.cx, ev.q, callable, instance.substs);
            let signature = Signature {
                params: inputs.iter().map(|&ty| ev.cx.display(ty, None)).collect(),
                result: ev.cx.display(output, None),
            };
            signatures.insert(name.clone(), signature);
        }
        let bytes = module.encode();
        wasmparser::validate(&bytes).expect("Bluing's module is valid");
        (bytes, signatures)
    })
}

fn wrapper_name(path: &str) -> String {
    format!("__run_{}", path.replace("::", "__"))
}

/// rustc's module of the program, with a wrapper exporting each function
/// to run.
fn compile_with_rustc(
    name: &str,
    text: &str,
    runs: &[Run],
    signatures: &BTreeMap<String, Signature>,
) -> Vec<u8> {
    let mut source = text.to_owned();
    let mut wrapped = Vec::new();
    for run in runs {
        if wrapped.contains(&run.path) {
            continue;
        }
        wrapped.push(run.path.clone());
        let signature = (signatures.get(&run.path)).unwrap_or_else(|| {
            panic!(
                "{name}: `{}` is exported and takes and gives scalars",
                run.path
            )
        });
        let params: Vec<String> = (signature.params.iter().enumerate())
            .map(|(index, ty)| format!("a{index}: {ty}"))
            .collect();
        let args: Vec<String> = (0..signature.params.len())
            .map(|index| format!("a{index}"))
            .collect();
        source.push_str(&format!(
            "\n#[unsafe(no_mangle)]\npub fn {}({}) -> {} {{ {}({}) }}\n",
            wrapper_name(&run.path),
            params.join(", "),
            signature.result,
            run.path,
            args.join(", "),
        ));
    }
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("run");
    fs::create_dir_all(&dir).expect("create the directory");
    let source_path = dir.join(format!("{name}.rs"));
    let output_path = dir.join(format!("{name}.wasm"));
    fs::write(&source_path, source).expect("write the source");
    let output = Command::new("rustc")
        .args(["--edition", "2024", "--crate-type", "cdylib"])
        .args(["--target", "wasm32-unknown-unknown", "-C", "panic=abort"])
        .arg("-o")
        .arg(&output_path)
        .arg(&source_path)
        .output()
        .expect("run rustc");
    assert!(
        output.status.success(),
        "rustc compiles {name}:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    fs::read(&output_path).expect("read rustc's module")
}

/// Calls `export` of `module` with `args`, giving its result as Rust
/// writes it, or the trap. A result narrower than its wasm value must be
/// extended as its type's signedness says if `extended` (Bluing keeps
/// them so); rustc gives no such promise.
fn call(
    module: &[u8],
    export: &str,
    args: &[String],
    signature: &Signature,
    extended: bool,
) -> String {
    // Fuel bounds a run, so that code that loops forever fails the test.
    let mut config = Config::default();
    config.consume_fuel(true);
    let engine = Engine::new(&config);
    let module = Module::new(&engine, module).expect("the module is valid");
    let mut store = Store::new(&engine, ());
    store.set_fuel(FUEL).expect("fuel is on");
    let instance = Linker::<()>::new(&engine)
        .instantiate_and_start(&mut store, &module)
        .expect("the module instantiates");
    let func =
        (instance.get_func(&store, export)).unwrap_or_else(|| panic!("`{export}` is exported"));
    assert_eq!(args.len(), signature.params.len(), "`{export}`'s arguments");
    let inputs: Vec<Val> = (args.iter().zip(&signature.params))
        .flat_map(|(arg, ty)| arg_vals(arg, ty))
        .collect();
    let mut outputs = vec![Val::I32(0); func.ty(&store).results().len()];
    match func.call(&mut store, &inputs, &mut outputs) {
        Ok(()) => result_of(&outputs, &signature.result, extended),
        Err(error) => match error.as_trap_code() {
            // Running out is no result to compare: the run is too long, or
            // never ends.
            Some(TrapCode::OutOfFuel) => panic!("`{export}` runs out of fuel"),
            Some(code) => format!("a trap ({code})"),
            None => panic!("`{export}` fails: {error}"),
        },
    }
}

/// The wasm values of `arg`, a literal of type `ty`.
fn arg_vals(arg: &str, ty: &str) -> Vec<Val> {
    match ty {
        "bool" => vec![Val::I32(i32::from(arg == "true"))],
        "char" => {
            let inner = (arg
                .strip_prefix('\'')
                .and_then(|arg| arg.strip_suffix('\'')))
            .expect("a character literal");
            let mut chars = inner.chars();
            let c = chars.next().expect("a character");
            assert!(chars.next().is_none(), "one character");
            vec![Val::I32(c as i32)]
        }
        "f32" => vec![Val::F32(F32::from(arg.parse::<f32>().expect("an f32")))],
        "f64" => vec![Val::F64(F64::from(arg.parse::<f64>().expect("an f64")))],
        _ => {
            let digits = arg.replace('_', "");
            let value: i128 = match digits.strip_prefix('-') {
                // `i128::MIN`'s digits negate only wrapping.
                Some(digits) => {
                    0i128.wrapping_sub(digits.parse::<u128>().expect("an integer") as i128)
                }
                None => digits.parse::<u128>().expect("an integer") as i128,
            };
            match ty {
                "u128" | "i128" => vec![Val::I64(value as i64), Val::I64((value >> 64) as i64)],
                "u64" | "i64" => vec![Val::I64(value as i64)],
                "u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "usize" | "isize" => {
                    vec![Val::I32(value as i32)]
                }
                _ => panic!("arguments of type `{ty}`"),
            }
        }
    }
}

/// The value of type `ty` that `outputs` are.
fn result_of(outputs: &[Val], ty: &str, extended: bool) -> String {
    match (ty, outputs.first()) {
        ("f32", Some(Val::F32(value))) => return float_result(f64::from(f32::from(*value))),
        ("f64", Some(Val::F64(value))) => return float_result(f64::from(*value)),
        _ => {}
    }
    let raw = match outputs.first() {
        Some(Val::I32(value)) => i64::from(*value),
        Some(Val::I64(value)) => *value,
        None => 0,
        Some(other) => panic!("an integer result, not {other:?}"),
    };
    // The value, extended from its width as its type says.
    let value = match ty {
        "()" => return "()".to_owned(),
        "bool" => {
            return match raw {
                0 => "false".to_owned(),
                1 => "true".to_owned(),
                _ => format!("an invalid bool ({raw})"),
            };
        }
        "char" | "u32" | "usize" => i64::from(raw as u32),
        "u8" => i64::from(raw as u8),
        "i8" => i64::from(raw as i8),
        "u16" => i64::from(raw as u16),
        "i16" => i64::from(raw as i16),
        "i32" | "isize" => i64::from(raw as i32),
        "u64" => return (raw as u64).to_string(),
        "i64" => return raw.to_string(),
        _ => panic!("results of type `{ty}`"),
    };
    if extended && i64::from(value as i32) != i64::from(raw as i32) {
        return format!("an {ty} not extended ({raw:#x})");
    }
    match ty {
        "char" => {
            char::from_u32(value as u32).map_or("an invalid char".to_owned(), |c| format!("{c:?}"))
        }
        _ => value.to_string(),
    }
}

/// A float result: its value exactly, or `NaN` for any NaN.
fn float_result(value: f64) -> String {
    if value.is_nan() {
        "NaN".to_owned()
    } else {
        // Debug formatting tells every other value apart, `-0.0` included.
        format!("{value:?}")
    }
}
