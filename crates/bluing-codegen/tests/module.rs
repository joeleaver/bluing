//! Writes modules from small programs' collected items and statics, and
//! checks them: valid wasm (with the features rustc's wasm32 target
//! enables), the stack first, and statics' memory with every pointer
//! relocated to its target's address or, for a function, its table index.
//! Lowering bodies is step 4: until then the functions here are only
//! `unreachable`, to have something to point at.

mod support;

use std::collections::BTreeMap;

use bluing_codegen::abi::{ValType, fn_abi_of_instance};
use bluing_codegen::memory::{MemoryLayout, STACK_SIZE};
use bluing_codegen::wasm::instr::Instr;
use bluing_codegen::wasm::module::{Export, ExportKind, Function, Global, Module};
use bluing_mir::interpret::GlobalAlloc;
use bluing_mir::mono::Reachability;
use bluing_mir::mono::collector::{MonoItem, collect};
use bluing_mir::mono::instance::{self, Instance};

/// The module, and the address of each static by name.
fn module_of(text: &str) -> (Vec<u8>, BTreeMap<String, u32>) {
    support::with_evaluator(text, |ev, analysis, script| {
        let reachability = Reachability::compute(ev, script);
        ev.q.build_other_crates();
        let mono = collect(ev, &[(script, &reachability)]);
        assert!(mono.diagnostics.is_empty(), "{:?}", mono.diagnostics);
        let mut module = Module::default();
        let mut indices: BTreeMap<Instance, u32> = BTreeMap::new();
        for item in &mono.items {
            if let MonoItem::Fn(instance) = *item {
                let abi = fn_abi_of_instance(ev, instance).expect("the ABI lays out");
                let ty = module.type_index(abi.wasm_sig());
                indices.insert(instance, module.functions.len() as u32);
                module.functions.push(Function {
                    ty,
                    locals: Vec::new(),
                    body: vec![Instr::Unreachable],
                    name: bluing_mir::mono::print::instance(ev.cx, instance),
                });
            }
        }
        let mut layout = MemoryLayout::default();
        let mut statics = BTreeMap::new();
        for item in &mono.items {
            if let MonoItem::Static(id) = *item {
                let alloc = ev.eval_static(id).expect("the static is evaluated");
                let address = layout.address(&ev.q.eval.globals, alloc);
                statics.insert(analysis.hir.statics[id].name.to_string(), address);
            }
        }
        // Each function pointed to gets a table slot, from 1.
        let mut slots: BTreeMap<u32, u32> = BTreeMap::new();
        let mut functions = Vec::new();
        for (&alloc, value) in &ev.q.eval.globals.allocs {
            if let GlobalAlloc::Function { callable, substs } = *value {
                functions.push((alloc, callable, substs));
            }
        }
        let mut table_index = BTreeMap::new();
        for (alloc, callable, substs) in functions {
            let instance = match instance::resolve(ev, callable, substs) {
                Ok(instance) => instance,
                Err(_) => continue,
            };
            let Some(&index) = indices.get(&instance) else {
                continue;
            };
            let slot = *slots.entry(index).or_insert_with(|| {
                module.table.push(index);
                module.table.len() as u32
            });
            table_index.insert(alloc, slot);
        }
        module.data = layout.data(&ev.q.eval.globals, &mut |alloc| table_index[&alloc]);
        module.memory_pages = layout.pages();
        module.globals.push(Global {
            ty: ValType::I32,
            mutable: true,
            init: Instr::I32Const(STACK_SIZE as i32),
        });
        // Each static's address, exported by its name.
        for (name, &address) in &statics {
            module.exports.push(Export {
                name: name.clone(),
                kind: ExportKind::Global,
                index: module.globals.len() as u32,
            });
            module.globals.push(Global {
                ty: ValType::I32,
                mutable: false,
                init: Instr::I32Const(address as i32),
            });
        }
        module.exports.push(Export {
            name: "memory".to_owned(),
            kind: ExportKind::Memory,
            index: 0,
        });
        (module.encode(), statics)
    })
}

/// The module's initial memory, from its data segments.
fn memory(bytes: &[u8]) -> Vec<u8> {
    let mut memory = Vec::new();
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        if let wasmparser::Payload::DataSection(reader) = payload.expect("a payload") {
            for data in reader {
                let data = data.expect("a data segment");
                let wasmparser::DataKind::Active { offset_expr, .. } = data.kind else {
                    panic!("data segments are active");
                };
                let mut ops = offset_expr.get_operators_reader();
                let wasmparser::Operator::I32Const { value } = ops.read().expect("an offset")
                else {
                    panic!("offsets are constants");
                };
                let start = value as usize;
                if memory.len() < start + data.data.len() {
                    memory.resize(start + data.data.len(), 0);
                }
                memory[start..start + data.data.len()].copy_from_slice(data.data);
            }
        }
    }
    memory
}

fn u32_at(memory: &[u8], address: u32) -> u32 {
    let at = address as usize;
    u32::from_le_bytes(memory[at..at + 4].try_into().expect("4 bytes"))
}

#[test]
fn statics_are_laid_out_after_the_stack_and_relocated() {
    let text = "
        pub static NUMBER: u32 = 0x1234_5678;
        pub static REF: &u32 = &NUMBER;
        pub static TEXT: &str = \"hello\";
        pub static PAIR: (u8, &u16) = (7, &0x0102);
        fn pointed() -> u8 { 3 }
        pub static FUNCTION: fn() -> u8 = pointed;
        pub static OPTION: Option<fn() -> u8> = Some(pointed as fn() -> u8);
        pub static NONE: Option<fn() -> u8> = None;
    ";
    let (bytes, statics) = module_of(text);
    wasmparser::validate(&bytes).expect("the module is valid");
    let memory = memory(&bytes);
    for &address in statics.values() {
        assert!(address >= STACK_SIZE, "statics come after the stack");
    }
    assert_eq!(u32_at(&memory, statics["NUMBER"]), 0x1234_5678);
    assert_eq!(u32_at(&memory, statics["REF"]), statics["NUMBER"]);
    let text_ptr = u32_at(&memory, statics["TEXT"]);
    let text_len = u32_at(&memory, statics["TEXT"] + 4);
    assert_eq!(
        &memory[text_ptr as usize..(text_ptr + text_len) as usize],
        b"hello"
    );
    // `(u8, &u16)`, as rustc lays it out: the `u8`, then the reference.
    assert_eq!(memory[statics["PAIR"] as usize], 7);
    let inner = u32_at(&memory, statics["PAIR"] + 4);
    assert_eq!(&memory[inner as usize..inner as usize + 2], &[0x02, 0x01]);
    // Functions are table indices from 1, the same for the same function;
    // `None` is the null pointer.
    let function = u32_at(&memory, statics["FUNCTION"]);
    assert_eq!(function, 1);
    assert_eq!(u32_at(&memory, statics["OPTION"]), function);
    assert_eq!(u32_at(&memory, statics["NONE"]), 0);
}

#[test]
fn signatures_follow_the_abi() {
    let text = "
        pub struct Three(pub u8, pub u8, pub u8);
        pub fn pair(a: (u32, f32), b: u128) -> (u32, u16) { loop {} }
        pub fn indirect(a: [u64; 3]) -> [u64; 3] { loop {} }
        pub fn small(a: Three, b: bool, c: ()) -> i64 { loop {} }
    ";
    let (bytes, _) = module_of(text);
    wasmparser::validate(&bytes).expect("the module is valid");
    let mut types = Vec::new();
    for payload in wasmparser::Parser::new(0).parse_all(&bytes) {
        if let wasmparser::Payload::TypeSection(reader) = payload.expect("a payload") {
            for group in reader.into_iter_err_on_gc_types() {
                let ty = group.expect("a type");
                types.push(format!("{:?} -> {:?}", ty.params(), ty.results()));
            }
        }
    }
    types.sort();
    let mut expected = vec![
        // `indirect`: the result through a pointer, the argument too.
        "[I32, I32] -> []".to_owned(),
        // `pair`: a pair as two values, a 128-bit integer as two `i64`s,
        // and a pair result as two results (multi-value).
        "[I32, F32, I64, I64] -> [I32, I32]".to_owned(),
        // `small`: an aggregate of 3 bytes as an integer, a `bool`, `()`
        // left out.
        "[I32, I32] -> [I64]".to_owned(),
    ];
    expected.sort();
    assert_eq!(types, expected);
}
