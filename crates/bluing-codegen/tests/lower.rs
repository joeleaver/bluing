//! Lowering bodies, besides running them (`run.rs`): modules' exports,
//! imports, builtins and table, and every function collected from the MIR test
//! programs lowered to valid wasm. Only drop glue is not lowered yet,
//! which no type needs before `std` has `Drop` (DESIGN.md).

mod support;

use std::fs;
use std::path::Path;

use bluing_codegen::lower::{Functions, codegen_module, exported_functions};
use bluing_codegen::wasm::instr::Instr;
use bluing_codegen::wasm::module::Module;
use bluing_mir::mono::Reachability;
use bluing_mir::mono::collector::collect;

/// Bluing's module of `text`, exporting its functions.
fn codegen(text: &str) -> Module {
    support::with_evaluator(text, |ev, _, script| {
        let reachability = Reachability::compute(ev, script);
        ev.q.build_other_crates();
        let mono = collect(ev, &[(script, &reachability)]);
        assert!(mono.diagnostics.is_empty(), "{:?}", mono.diagnostics);
        let exports = exported_functions(ev, &mono, script, &reachability);
        codegen_module(ev, &mono, &exports, None)
    })
}

#[test]
fn modules_export_their_functions_and_memory() {
    let module = codegen(
        "pub fn one() -> u8 { 1 }\nfn private() {}\npub mod m { pub fn two() -> u8 { 2 } }",
    );
    let mut names: Vec<&str> = module.exports.iter().map(|e| e.name.as_str()).collect();
    names.sort();
    assert_eq!(names, ["m::two", "memory", "one"]);
    wasmparser::validate(&module.encode()).expect("the module is valid");
}

#[test]
fn builtins_are_added_once_when_called() {
    let names = |text: &str| -> Vec<String> {
        let module = codegen(text);
        wasmparser::validate(&module.encode()).expect("the module is valid");
        module.functions.iter().map(|f| f.name.clone()).collect()
    };
    assert_eq!(
        names("pub fn add(a: u128, b: u128) -> bool { a + b == 0 }"),
        ["add"]
    );
    assert_eq!(
        names("pub fn shifts(a: u128, b: i128) -> bool { a << 3 == a << 4 && b >> 1 == b >> 2 }"),
        ["shifts", "__ashlti3", "__ashrti3"]
    );
    // A builtin's own calls are added as it is written.
    assert_eq!(
        names("pub fn quotient(a: i128, b: i128) -> bool { a / b == 0 }"),
        [
            "quotient",
            "__divti3",
            "__udivti3",
            "u128_div_rem",
            "__lshrti3",
            "__multi3",
            "__ashlti3"
        ]
    );
    assert_eq!(
        names("pub fn rem(a: f64, b: f64) -> f64 { a % b }"),
        [
            "rem",
            "fmod",
            "fmod::reduction::<f64>",
            "__ashlti3",
            "__udivti3",
            "__umodti3",
            "linear_mul_reduction::<u64>",
            "u128_div_rem",
            "__multi3",
            "__lshrti3"
        ]
    );
}

#[test]
fn functions_made_pointers_have_one_slot_each() {
    let module = codegen(
        "fn one() -> u8 { 1 }
         fn two() -> u8 { 2 }
         const ONE: fn() -> u8 = one;
         pub fn both(first: bool) -> u8 {
             let f: fn() -> u8 = if first { one } else { two };
             let g: fn() -> u8 = one;
             f() + g() + ONE()
         }",
    );
    wasmparser::validate(&module.encode()).expect("the module is valid");
    // In the order lowering reached them.
    let mut names: Vec<&str> = (module.table.iter())
        .map(|&index| function_name(&module, index))
        .collect();
    names.sort();
    assert_eq!(names, ["one", "two"]);
}

/// The name of function `index` of `module`, imported or defined.
fn function_name(module: &Module, index: u32) -> &str {
    let index = index as usize;
    match module.imports.get(index) {
        Some(import) => &import.name,
        None => &module.functions[index - module.imports.len()].name,
    }
}

/// The functions the host provides are imported once each, if code calls
/// them, before the module's own functions: the calls and pointers
/// reach them by those indices.
#[test]
fn functions_the_host_provides_are_imports() {
    let module = codegen("pub fn none() -> u8 { 1 }");
    assert!(module.imports.is_empty());
    let module = codegen(
        "pub fn ends(code: i32) -> ! { std::process::exit(code) }
         pub fn ends_too(code: i32) { if code == 0 { std::process::exit(1) } }",
    );
    wasmparser::validate(&module.encode()).expect("the module is valid");
    let imports: Vec<(&str, &str)> = (module.imports.iter())
        .map(|import| (import.module.as_str(), import.name.as_str()))
        .collect();
    assert_eq!(imports, [("wasi_snapshot_preview1", "proc_exit")]);
    let sig = &module.types[module.imports[0].ty as usize];
    assert_eq!(sig.params, [bluing_codegen::abi::ValType::I32]);
    assert!(sig.results.is_empty());
    // `std`'s `exit` calls the import, which is function 0.
    let exit = (module.functions.iter())
        .find(|f| f.name == "std::sys::exit")
        .expect("`std::sys::exit` is a function");
    assert!(exit.body.contains(&Instr::Call(0)));
    let exports: Vec<&str> = (module.exports.iter())
        .map(|export| function_name(&module, export.index))
        .filter(|name| name.starts_with("end"))
        .collect();
    assert_eq!(exports, ["ends", "ends_too"]);
}

/// Every function collected from each program of `bluing-mir`'s tests:
/// lowered, it is valid wasm (with the functions that are not in place
/// as `unreachable`, so calls keep their indices).
#[test]
fn collected_functions_lower() {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../bluing-mir/tests");
    let mut programs = Vec::new();
    for dir in ["mir", "runtime", "promoted", "mono", "statics"] {
        for entry in fs::read_dir(tests.join(dir)).expect("read the directory") {
            let path = entry.expect("read an entry").path();
            if path.extension().is_some_and(|ext| ext == "blu") {
                programs.push(path);
            }
        }
    }
    programs.sort();
    let mut lowered = 0;
    for program in &programs {
        let text = fs::read_to_string(program).expect("read the program");
        support::with_evaluator(&text, |ev, _, script| {
            let reachability = Reachability::compute(ev, script);
            ev.q.build_other_crates();
            let mono = collect(ev, &[(script, &reachability)]);
            assert!(mono.diagnostics.is_empty(), "{:?}", mono.diagnostics);
            lowered += Functions::of(&mono).instances.len();
            let module = codegen_module(ev, &mono, &[], None);
            if let Err(error) = wasmparser::validate(&module.encode()) {
                panic!("{}: {error}", program.display());
            }
        });
    }
    assert!(lowered > 100, "{lowered} lowered");
}
