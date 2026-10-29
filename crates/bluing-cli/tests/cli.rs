//! The `blu` command: `check` reports and writes nothing; `build` writes
//! the module, named after the root in the current directory or as `-o`
//! says, and none for a script with errors; `run` runs it, ending with
//! its status (134 if it traps). A script is an executable unless
//! `--crate-type lib` says otherwise, as with `rustc main.rs`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A new empty directory for one test.
fn dir(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("cli")
        .join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create the directory");
    dir
}

fn blu(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_blu"))
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run blu")
}

/// Whether `path` holds a wasm module (its magic number and version).
fn is_module(path: &Path) -> bool {
    fs::read(path).is_ok_and(|bytes| bytes.starts_with(b"\0asm\x01\0\0\0"))
}

const SCRIPT: &str = "pub fn add(a: u32, b: u32) -> u32 { a + b }\nfn main() {}\n";

/// The names a module exports, sorted.
fn exports(path: &Path) -> Vec<String> {
    let bytes = fs::read(path).expect("read the module");
    let mut names = Vec::new();
    for payload in wasmparser::Parser::new(0).parse_all(&bytes) {
        if let Ok(wasmparser::Payload::ExportSection(reader)) = payload {
            for export in reader {
                names.push(export.expect("an export").name.to_owned());
            }
        }
    }
    names.sort();
    names
}

#[test]
fn build_writes_the_module_named_after_the_root() {
    let dir = dir("named");
    fs::write(dir.join("main.blu"), SCRIPT).expect("write the script");
    let output = blu(&dir, &["build", "main.blu"]);
    assert!(output.status.success(), "{output:?}");
    assert!(is_module(&dir.join("main.wasm")));
    assert_eq!(exports(&dir.join("main.wasm")), ["_start", "memory"]);
}

#[test]
fn crate_type_lib_builds_a_library() {
    let dir = dir("library");
    let library = "pub fn add(a: u32, b: u32) -> u32 { a + b }\n";
    fs::write(dir.join("main.blu"), library).expect("write the script");
    let output = blu(&dir, &["build", "--crate-type", "lib", "main.blu"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(exports(&dir.join("main.wasm")), ["add", "memory"]);
    // As an executable, it has no `main`.
    let output = blu(&dir, &["check", "--crate-type", "bin", "main.blu"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("error[no-main]"));
    // Other crate types are not Bluing's.
    let output = blu(&dir, &["check", "--crate-type", "dylib", "main.blu"]);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
}

#[test]
fn build_writes_where_o_says() {
    let dir = dir("output");
    fs::write(dir.join("main.blu"), SCRIPT).expect("write the script");
    let output = blu(&dir, &["build", "-o", "out.wasm", "main.blu"]);
    assert!(output.status.success(), "{output:?}");
    assert!(is_module(&dir.join("out.wasm")));
    assert!(!dir.join("main.wasm").exists());
}

#[test]
fn check_writes_nothing() {
    let dir = dir("check");
    fs::write(dir.join("main.blu"), SCRIPT).expect("write the script");
    let output = blu(&dir, &["check", "main.blu"]);
    assert!(output.status.success(), "{output:?}");
    assert!(!dir.join("main.wasm").exists());
}

#[test]
fn a_script_with_errors_builds_nothing() {
    let dir = dir("errors");
    fs::write(dir.join("main.blu"), "pub fn f() -> u32 { true }\n").expect("write the script");
    let output = blu(&dir, &["build", "main.blu"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("error[type-mismatch]"));
    assert!(!dir.join("main.wasm").exists());
}

#[test]
fn o_needs_a_path_and_only_build_takes_it() {
    let dir = dir("usage");
    fs::write(dir.join("main.blu"), SCRIPT).expect("write the script");
    assert_eq!(
        blu(&dir, &["build", "main.blu", "-o"]).status.code(),
        Some(2)
    );
    assert_eq!(
        blu(&dir, &["check", "-o", "x.wasm", "main.blu"])
            .status
            .code(),
        Some(2)
    );
}

#[test]
fn run_ends_with_the_scripts_status() {
    let dir = dir("run");
    let run = |text: &str| {
        fs::write(dir.join("main.blu"), text).expect("write the script");
        blu(&dir, &["run", "main.blu"])
    };
    let output = run("fn main() {}\n");
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stdout.is_empty() && output.stderr.is_empty());
    let output = run("fn main() { std::process::exit(3) }\n");
    assert_eq!(output.status.code(), Some(3), "{output:?}");
    // The low 8 bits, as Unix keeps them.
    let output = run("fn main() { std::process::exit(-1) }\n");
    assert_eq!(output.status.code(), Some(255), "{output:?}");
    // Nothing is written: running builds no file.
    assert!(!dir.join("main.wasm").exists());
}

#[test]
fn run_reports_traps_and_errors() {
    let dir = dir("run_traps");
    let run = |text: &str| {
        fs::write(dir.join("main.blu"), text).expect("write the script");
        blu(&dir, &["run", "main.blu"])
    };
    let output = run("fn main() { std::process::abort() }\n");
    assert_eq!(output.status.code(), Some(134), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("panicked or aborted"));
    let output = run(
        "fn at(i: usize) -> u8 { let a = [1u8, 2]; a[i] }\nfn main() { let _ = at(at(1) as usize); }\n",
    );
    assert_eq!(output.status.code(), Some(134), "{output:?}");
    // A script with errors does not run.
    let output = run("pub fn f() {}\n");
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stderr).contains("error[no-main]"));
    // `run` takes executables only, and writes no file.
    let output = blu(&dir, &["run", "--crate-type", "lib", "main.blu"]);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert_eq!(
        blu(&dir, &["run", "-o", "x.wasm", "main.blu"])
            .status
            .code(),
        Some(2)
    );
}
