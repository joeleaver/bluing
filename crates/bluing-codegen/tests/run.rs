//! Runs functions as Bluing and rustc compile them, and compares what they
//! give. Each program in `tests/run` has lines `// run: f(1, true)`
//! naming an exported function and its arguments (literals of its
//! parameters' types, integers in decimal or `0x` hexadecimal). Bluing's module exports the function by its path;
//! rustc compiles the same file as a `cdylib` for `wasm32-wasip1` with a
//! generated `#[no_mangle]` wrapper that calls it. Both run on `wasmi`
//! with the WASI host (`bluing-wasi`), and the results, traps or exit
//! statuses (`std::process::exit`) must agree.
//!
//! The two modules' ABIs agree only for scalars (rustc returns a pair or
//! a 128-bit integer through a pointer, Bluing a pair as two results), so
//! a function called from here takes integers, floats, `bool`s, `char`s
//! or `()`, and gives one of those, a 128-bit integer, or a tuple of
//! scalars. Each part of a 128-bit integer (its halves) or a tuple (its
//! fields) is given by a wrapper of its own, added to the program for
//! both compilers. A float argument is anything `str::parse` reads (`inf`
//! and `NaN` among them); float results compare by their bits, but NaNs,
//! whose sign and payload Rust leaves unspecified, are all alike.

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
use bluing_wasi::Wasi;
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
        let signatures = signatures_of(&text);
        let (bluing_wrappers, rustc_wrappers) = wrappers(&name, &runs, &signatures);
        let bluing = compile_with_bluing(&format!("{text}{bluing_wrappers}"));
        let rustc = compile_with_rustc(&name, &format!("{text}{rustc_wrappers}"));
        for run in &runs {
            let signature = &signatures[&run.path];
            let ours = run_on(&bluing, run, signature, true);
            let theirs = run_on(&rustc, run, signature, false);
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

/// A part of a result given by a wrapper of its own: the wrapper's name's
/// suffix, the part's type, and its expression, of the call (`{}`).
struct Part {
    suffix: String,
    ty: String,
    expr: String,
}

/// The parts of a result of type `ty` given by wrappers of their own, or
/// `None` for a scalar, given whole.
fn parts_of(ty: &str) -> Option<Vec<Part>> {
    let part = |suffix: &str, ty: &str, expr: &str| Part {
        suffix: suffix.to_owned(),
        ty: ty.to_owned(),
        expr: expr.to_owned(),
    };
    match ty {
        "u128" | "i128" => Some(vec![
            part("lo", "u64", "{} as u64"),
            part("hi", "u64", "({} >> 64) as u64"),
        ]),
        "()" => None,
        _ => {
            let fields = ty.strip_prefix('(')?.strip_suffix(')')?;
            let fields = (fields.split(',').map(str::trim)).filter(|field| !field.is_empty());
            let parts = (fields.enumerate())
                .map(|(index, field)| {
                    assert!(
                        parts_of(field).is_none(),
                        "a tuple result's fields are scalars"
                    );
                    part(&index.to_string(), field, &format!("{{}}.{index}"))
                })
                .collect();
            Some(parts)
        }
    }
}

/// The signatures of the functions the program exports that take scalars
/// and give a scalar, a 128-bit integer or a tuple of scalars.
fn signatures_of(text: &str) -> BTreeMap<String, Signature> {
    support::with_evaluator(text, |ev, _, script| {
        let reachability = Reachability::compute(ev, script);
        ev.q.build_other_crates();
        let mono = collect(ev, &[(script, &reachability)]);
        assert!(mono.diagnostics.is_empty(), "{:?}", mono.diagnostics);
        let mut signatures = BTreeMap::new();
        for (name, instance) in exported_functions(ev, &mono, script, &reachability) {
            let InstanceDef::Item(callable) = instance.def else {
                unreachable!("exports are functions")
            };
            let abi = fn_abi_of_instance(ev, instance).expect("the ABI lays out");
            let scalar =
                |mode: PassMode| matches!(mode, PassMode::Direct { .. } | PassMode::Ignore);
            let (inputs, output) = ev.env.callable_sig(ev.cx, ev.q, callable, instance.substs);
            let result = ev.cx.display(output, None);
            if !abi.args.iter().all(|arg| scalar(arg.mode))
                || !(scalar(abi.ret.mode) || parts_of(&result).is_some())
            {
                continue;
            }
            let signature = Signature {
                params: inputs.iter().map(|&ty| ev.cx.display(ty, None)).collect(),
                result,
            };
            signatures.insert(name, signature);
        }
        signatures
    })
}

/// Bluing's module of the program.
fn compile_with_bluing(text: &str) -> Vec<u8> {
    support::with_evaluator(text, |ev, _, script| {
        let reachability = Reachability::compute(ev, script);
        ev.q.build_other_crates();
        let mono = collect(ev, &[(script, &reachability)]);
        assert!(mono.diagnostics.is_empty(), "{:?}", mono.diagnostics);
        let exports = exported_functions(ev, &mono, script, &reachability);
        let module = codegen_module(ev, &mono, &exports, None);
        let bytes = module.encode();
        wasmparser::validate(&bytes).expect("Bluing's module is valid");
        bytes
    })
}

fn wrapper_name(path: &str) -> String {
    format!("__run_{}", path.replace("::", "__"))
}

fn part_name(path: &str, part: &Part) -> String {
    format!("{}__{}", wrapper_name(path), part.suffix)
}

/// The wrappers to add to the program for Bluing (one per part of a
/// result given in parts) and for rustc (those, and one per function
/// whose result is given whole).
fn wrappers(
    name: &str,
    runs: &[Run],
    signatures: &BTreeMap<String, Signature>,
) -> (String, String) {
    let mut bluing = String::new();
    let mut rustc = String::new();
    let mut wrapped = Vec::new();
    for run in runs {
        if wrapped.contains(&run.path) {
            continue;
        }
        wrapped.push(run.path.clone());
        let signature = (signatures.get(&run.path)).unwrap_or_else(|| {
            panic!(
                "{name}: `{}` is exported, takes scalars and gives a scalar, \
                 a 128-bit integer or a tuple of scalars",
                run.path
            )
        });
        let params: Vec<String> = (signature.params.iter().enumerate())
            .map(|(index, ty)| format!("a{index}: {ty}"))
            .collect();
        let params = params.join(", ");
        let args: Vec<String> = (0..signature.params.len())
            .map(|index| format!("a{index}"))
            .collect();
        let call = format!("{}({})", run.path, args.join(", "));
        match parts_of(&signature.result) {
            None => rustc.push_str(&format!(
                "\n#[unsafe(no_mangle)]\npub fn {}({params}) -> {} {{ {call} }}\n",
                wrapper_name(&run.path),
                signature.result,
            )),
            Some(parts) => {
                for part in parts {
                    let wrapper = format!(
                        "pub fn {}({params}) -> {} {{ {} }}\n",
                        part_name(&run.path, &part),
                        part.ty,
                        part.expr.replace("{}", &call),
                    );
                    bluing.push_str(&format!("\n{wrapper}"));
                    rustc.push_str(&format!("\n#[unsafe(no_mangle)]\n{wrapper}"));
                }
            }
        }
    }
    (bluing, rustc)
}

/// rustc's module of the program, wrappers included.
fn compile_with_rustc(name: &str, source: &str) -> Vec<u8> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("run");
    fs::create_dir_all(&dir).expect("create the directory");
    let source_path = dir.join(format!("{name}.rs"));
    let output_path = dir.join(format!("{name}.wasm"));
    fs::write(&source_path, source).expect("write the source");
    let output = Command::new("rustc")
        .args(["--edition", "2024", "--crate-type", "cdylib"])
        .args(["--target", "wasm32-wasip1", "-C", "panic=abort"])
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

/// What `run` gives on `module` (Bluing's if `bluing`): its result as
/// Rust writes it, the trap, or the exit status.
fn run_on(module: &[u8], run: &Run, signature: &Signature, bluing: bool) -> String {
    let Some(parts) = parts_of(&signature.result) else {
        let export = if bluing {
            run.path.clone()
        } else {
            wrapper_name(&run.path)
        };
        return match call(module, &export, &run.args, &signature.params) {
            Ok(outputs) => result_of(&outputs, &signature.result, bluing),
            Err(trap) => trap,
        };
    };
    let mut values = Vec::new();
    for part in &parts {
        let export = part_name(&run.path, part);
        match call(module, &export, &run.args, &signature.params) {
            Ok(outputs) => values.push((outputs, part)),
            Err(trap) => return trap,
        }
    }
    match signature.result.as_str() {
        "u128" | "i128" => {
            let [(lo, _), (hi, _)] = &values[..] else {
                unreachable!("two halves")
            };
            let half = |outputs: &[Val]| match outputs {
                [Val::I64(half)] => *half as u64,
                _ => panic!("a half is a `u64`"),
            };
            let value = u128::from(half(hi)) << 64 | u128::from(half(lo));
            if signature.result == "i128" {
                (value as i128).to_string()
            } else {
                value.to_string()
            }
        }
        _ => {
            let fields: Vec<String> = (values.iter())
                .map(|(outputs, part)| result_of(outputs, &part.ty, bluing))
                .collect();
            format!("({})", fields.join(", "))
        }
    }
}

/// Calls `export` of `module` with `args`, of types `params`, giving its
/// wasm results, or the trap or exit status.
fn call(
    module: &[u8],
    export: &str,
    args: &[String],
    params: &[String],
) -> Result<Vec<Val>, String> {
    // Fuel bounds a run, so that code that loops forever fails the test.
    let mut config = Config::default();
    config.consume_fuel(true);
    let engine = Engine::new(&config);
    let module = Module::new(&engine, module).expect("the module is valid");
    let mut store = Store::new(&engine, Wasi::capture());
    store.set_fuel(FUEL).expect("fuel is on");
    let mut linker = Linker::<Wasi>::new(&engine);
    bluing_wasi::add_to_linker(&mut linker, |wasi| wasi).expect("WASI is defined once");
    let instance = linker
        .instantiate_and_start(&mut store, &module)
        .expect("the module instantiates");
    let func =
        (instance.get_func(&store, export)).unwrap_or_else(|| panic!("`{export}` is exported"));
    assert_eq!(args.len(), params.len(), "`{export}`'s arguments");
    let inputs: Vec<Val> = (args.iter().zip(params))
        .flat_map(|(arg, ty)| arg_vals(arg, ty))
        .collect();
    let mut outputs = vec![Val::I32(0); func.ty(&store).results().len()];
    match func.call(&mut store, &inputs, &mut outputs) {
        Ok(()) => Ok(outputs),
        Err(error) => match error.as_trap_code() {
            // Running out is no result to compare: the run is too long, or
            // never ends.
            Some(TrapCode::OutOfFuel) => panic!("`{export}` runs out of fuel"),
            Some(code) => Err(format!("a trap ({code})")),
            None => match bluing_wasi::exit_status(&error) {
                Some(status) => Err(format!("exit {status}")),
                None => panic!("`{export}` fails: {error}"),
            },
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
            let magnitude = |digits: &str| match digits.strip_prefix("0x") {
                Some(hex) => u128::from_str_radix(hex, 16).expect("a hexadecimal integer"),
                None => digits.parse::<u128>().expect("an integer"),
            };
            let value: i128 = match digits.strip_prefix('-') {
                // `i128::MIN`'s digits negate only wrapping.
                Some(digits) => 0i128.wrapping_sub(magnitude(digits) as i128),
                None => magnitude(&digits) as i128,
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

/// The value of type `ty` that `outputs` are. A result narrower than its
/// wasm value must be extended as its type's signedness says if
/// `extended` (Bluing keeps them so); rustc gives no such promise.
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
