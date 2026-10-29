//! Lowering bodies, besides running them (`run.rs`): what is not lowered
//! yet is reported, and every function collected from the MIR test
//! programs either lowers to valid wasm or is reported, never a panic.

mod support;

use std::fs;
use std::path::Path;

use bluing_codegen::abi::WasmSig;
use bluing_codegen::lower::{
    Functions, Unsupported, codegen_module, exported_functions, lower_function, new_module,
};
use bluing_codegen::wasm::instr::Instr;
use bluing_codegen::wasm::module::{Function, Module};
use bluing_mir::mono::Reachability;
use bluing_mir::mono::collector::collect;

/// Bluing's module of `text`, exporting its functions.
fn codegen(text: &str) -> Result<Module, Unsupported> {
    support::with_evaluator(text, |ev, _, script| {
        let reachability = Reachability::compute(ev, script);
        ev.q.build_other_crates();
        let mono = collect(ev, &[(script, &reachability)]);
        assert!(mono.diagnostics.is_empty(), "{:?}", mono.diagnostics);
        let exports = exported_functions(ev, &mono, script, &reachability);
        codegen_module(ev, &mono, &exports)
    })
}

#[test]
fn what_is_not_lowered_yet_is_reported() {
    let cases = [
        (
            "pub fn array() -> u8 { let a = [7u8; 16]; let r = &a; r[3] }",
            "indexing, in `array`",
        ),
        (
            "pub fn some(x: u32) -> Option<u32> { Some(x) }",
            "enums of several variants, in `some`",
        ),
        (
            "const T: [u8; 4] = [1, 2, 3, 4];\n\
             pub fn t() -> u32 { let a = T; let p = &a as *const [u8; 4] as *const u32; unsafe { *p } }",
            "constants in memory, in `t`",
        ),
        (
            "pub fn first(s: &[u8]) -> u8 { s[0] }",
            "wide pointers, in `first`",
        ),
    ];
    for (text, expected) in cases {
        let Err(error) = codegen(text) else {
            panic!("{text} is not lowered yet")
        };
        assert_eq!(error, Unsupported(expected.to_owned()), "{text}");
    }
}

#[test]
fn modules_export_their_functions_and_memory() {
    let module = codegen(
        "pub fn one() -> u8 { 1 }\nfn private() {}\npub mod m { pub fn two() -> u8 { 2 } }",
    )
    .expect("lowered");
    let mut names: Vec<&str> = module.exports.iter().map(|e| e.name.as_str()).collect();
    names.sort();
    assert_eq!(names, ["m::two", "memory", "one"]);
    wasmparser::validate(&module.encode()).expect("the module is valid");
}

#[test]
fn builtins_are_added_once_when_called() {
    let names = |text: &str| -> Vec<String> {
        let module = codegen(text).expect("lowered");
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
    )
    .expect("lowered");
    wasmparser::validate(&module.encode()).expect("the module is valid");
    // In the order lowering reached them.
    let mut names: Vec<&str> = (module.table.iter())
        .map(|&index| module.functions[index as usize].name.as_str())
        .collect();
    names.sort();
    assert_eq!(names, ["one", "two"]);
}

/// Every function collected from each program of `bluing-mir`'s tests:
/// lowered, it is valid wasm (with the functions that are not in place
/// as `unreachable`, so calls keep their indices).
#[test]
fn collected_functions_lower_or_are_reported() {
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
    let (mut lowered, mut reported) = (0, 0);
    for program in &programs {
        let text = fs::read_to_string(program).expect("read the program");
        support::with_evaluator(&text, |ev, _, script| {
            let reachability = Reachability::compute(ev, script);
            ev.q.build_other_crates();
            let mono = collect(ev, &[(script, &reachability)]);
            assert!(mono.diagnostics.is_empty(), "{:?}", mono.diagnostics);
            let mut functions = Functions::of(&mono);
            let mut module = new_module();
            for index in 0..functions.instances.len() {
                let instance = functions.instances[index];
                let function =
                    match lower_function(ev, &mono, &mut functions, &mut module, instance) {
                        Ok(function) => {
                            lowered += 1;
                            function
                        }
                        Err(_) => {
                            reported += 1;
                            // In its place, a function of its type.
                            let sig = bluing_codegen::abi::fn_abi_of_instance(ev, instance)
                                .map_or_else(
                                    |_| WasmSig {
                                        params: Vec::new(),
                                        results: Vec::new(),
                                    },
                                    |abi| abi.wasm_sig(),
                                );
                            Function {
                                ty: module.type_index(sig),
                                locals: Vec::new(),
                                body: vec![Instr::Unreachable],
                                name: String::new(),
                            }
                        }
                    };
                module.functions.push(function);
            }
            functions.finish(&mut module);
            if let Err(error) = wasmparser::validate(&module.encode()) {
                panic!("{}: {error}", program.display());
            }
        });
    }
    // Most code uses operators or memory, which later steps lower.
    assert!(
        lowered > 40 && reported > 0,
        "{lowered} lowered, {reported} reported"
    );
}
