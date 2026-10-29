//! Runs scripts as executables, as Bluing and rustc compile them, and
//! compares how they end. Each `tests/scripts/*.blu` is a binary crate:
//! Bluing builds it with `CrateType::Bin`, rustc with `--crate-type bin
//! --target wasm32-wasip1 -C panic=abort`, and both modules' `_start`
//! runs on wasmi with `bluing-wasi`'s WASI functions, capturing output.
//! The exit status (0 when `_start` returns, or `proc_exit`'s) or the
//! trap, and stdout, must agree, and match the file's `// exit: N` or
//! `// trap` line, so that a script cannot pass by both compilers being
//! wrong alike. rustc's stderr has its panic messages, which need `fmt`
//! (milestone 6): it is not compared, and Bluing's must be empty.

mod support;

use std::fs;
use std::path::Path;
use std::process::Command;

use bluing::{CrateType, Options};
use bluing_wasi::Wasi;
use wasmi::{Config, Engine, Linker, Module, Store, TrapCode};

/// How much a run may take: far more than any script here needs.
const FUEL: u64 = 100_000_000;

/// How a run ended, and what it wrote.
#[derive(Debug, PartialEq, Eq)]
struct Outcome {
    /// `exit N`, or `trap` with its code.
    end: String,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

#[test]
fn scripts_run_as_rustcs() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/scripts");
    let mut scripts: Vec<_> = fs::read_dir(&dir)
        .expect("read tests/scripts")
        .map(|entry| entry.expect("read an entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "blu"))
        .collect();
    scripts.sort();
    assert!(!scripts.is_empty());
    let mut failures = Vec::new();
    for script in scripts {
        let name = script
            .file_stem()
            .expect("a name")
            .to_string_lossy()
            .into_owned();
        let text = fs::read_to_string(&script).expect("read the script");
        let expected = expected_end(&text);
        let options = Options {
            crate_type: CrateType::Bin,
            ..Options::default()
        };
        let checked = support::check_files_with(&[("main.blu", &text)], &options);
        let Some(bluing) = checked.module else {
            failures.push(format!(
                "{name}: Bluing rejects it:\n{}",
                support::render(&checked)
            ));
            continue;
        };
        let ours = run(&bluing);
        let theirs = run(&compile_with_rustc(&name, &text));
        if ours.end != theirs.end || ours.stdout != theirs.stdout {
            failures.push(format!("{name}: Bluing gives {ours:?}, rustc {theirs:?}"));
        } else if ours.end != expected {
            failures.push(format!(
                "{name}: both give `{}`, not `{expected}`",
                ours.end
            ));
        } else if !ours.stderr.is_empty() {
            failures.push(format!(
                "{name}: Bluing writes to stderr: {:?}",
                ours.stderr
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The end the script's `// exit: N` or `// trap` line expects.
fn expected_end(text: &str) -> String {
    let ends: Vec<String> = text
        .lines()
        .filter_map(|line| {
            if let Some(status) = line.strip_prefix("// exit:") {
                let status: i32 = status.trim().parse().expect("an exit status");
                Some(format!("exit {status}"))
            } else {
                (line.trim() == "// trap").then(|| "trap (unreachable)".to_owned())
            }
        })
        .collect();
    let [end] = &ends[..] else {
        panic!("a script says how it ends, once")
    };
    end.clone()
}

/// rustc's module of the script, as an executable for WASI.
fn compile_with_rustc(name: &str, source: &str) -> Vec<u8> {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("scripts");
    fs::create_dir_all(&dir).expect("create the directory");
    let source_path = dir.join(format!("{name}.rs"));
    let output_path = dir.join(format!("{name}.wasm"));
    fs::write(&source_path, source).expect("write the source");
    let output = Command::new("rustc")
        .args(["--edition", "2024", "--crate-type", "bin"])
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

/// Runs `module`'s `_start` with captured output.
fn run(module: &[u8]) -> Outcome {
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
    let start = instance
        .get_typed_func::<(), ()>(&store, bluing::START)
        .expect("`_start` is exported");
    let end = match start.call(&mut store, ()) {
        Ok(()) => "exit 0".to_owned(),
        Err(error) => match (bluing_wasi::exit_status(&error), error.as_trap_code()) {
            (Some(status), _) => format!("exit {status}"),
            (None, Some(TrapCode::OutOfFuel)) => panic!("a script runs out of fuel"),
            (None, Some(code)) => format!("trap ({})", trap_name(code)),
            (None, None) => panic!("`_start` fails: {error}"),
        },
    };
    let wasi = store.data();
    Outcome {
        end,
        stdout: wasi.stdout.captured().to_vec(),
        stderr: wasi.stderr.captured().to_vec(),
    }
}

/// A short name for a trap, as `// trap` lines expect.
fn trap_name(code: TrapCode) -> &'static str {
    match code {
        TrapCode::UnreachableCodeReached => "unreachable",
        TrapCode::MemoryOutOfBounds => "memory out of bounds",
        TrapCode::StackOverflow => "stack overflow",
        _ => "other",
    }
}
