//! The encoder writes what `wasmparser` reads back: every instruction
//! form, in a valid module.

use bluing_codegen::abi::{ValType, WasmSig};
use bluing_codegen::wasm::instr::{BlockType, Instr, Load, MemArg, Store};
use bluing_codegen::wasm::module::{DataSegment, Export, ExportKind, Function, Global, Module};
use bluing_codegen::wasm::num::{Num, TruncSat};

#[test]
fn every_instruction_form_reads_back() {
    let mut module = Module::default();
    let unary = module.type_index(WasmSig {
        params: vec![ValType::I32],
        results: vec![ValType::I32],
    });
    let pair = module.type_index(WasmSig {
        params: vec![],
        results: vec![ValType::I32, ValType::F64],
    });
    let arg = MemArg {
        align: 2,
        offset: 8,
    };
    let body = vec![
        Instr::Block(BlockType::Empty),
        Instr::Loop(BlockType::Value(ValType::I64)),
        Instr::I64Const(i64::MIN),
        Instr::End,
        Instr::Drop,
        Instr::LocalGet(0),
        Instr::BrIf(0),
        Instr::LocalGet(0),
        Instr::BrTable(vec![0, 0], 0),
        Instr::End,
        Instr::Block(BlockType::Func(pair)),
        Instr::I32Const(-1),
        Instr::F64Const(f64::NAN.to_bits()),
        Instr::End,
        Instr::Drop,
        Instr::LocalSet(1),
        Instr::LocalGet(1),
        Instr::If(BlockType::Value(ValType::I32)),
        Instr::I32Const(1),
        Instr::Else,
        Instr::F32Const(1.5f32.to_bits()),
        Instr::TruncSat(TruncSat::I32F32S),
        Instr::End,
        Instr::LocalTee(1),
        Instr::Load(
            Load::I32U16S,
            MemArg {
                align: 1,
                offset: 2,
            },
        ),
        Instr::Num(Num::I32Extend8S),
        Instr::GlobalGet(0),
        Instr::Num(Num::I32Add),
        Instr::GlobalSet(0),
        Instr::I32Const(16),
        Instr::I64Const(7),
        Instr::Store(Store::I64U32, arg),
        Instr::I32Const(0),
        Instr::I32Const(0),
        Instr::I32Const(4),
        Instr::MemoryCopy,
        Instr::I32Const(0),
        Instr::I32Const(0),
        Instr::I32Const(4),
        Instr::MemoryFill,
        Instr::MemorySize,
        Instr::MemoryGrow,
        Instr::Drop,
        Instr::I32Const(1),
        Instr::I32Const(2),
        Instr::LocalGet(0),
        Instr::Select,
        Instr::I32Const(1),
        Instr::CallIndirect(unary),
        Instr::Call(0),
        Instr::Nop,
        Instr::Return,
        Instr::Unreachable,
    ];
    module.functions.push(Function {
        ty: unary,
        locals: vec![ValType::I32],
        body,
        name: "all".to_owned(),
    });
    module.table.push(0);
    module.memory_pages = 1;
    module.globals.push(Global {
        ty: ValType::I32,
        mutable: true,
        init: Instr::I32Const(1024),
    });
    module.exports.push(Export {
        name: "all".to_owned(),
        kind: ExportKind::Func,
        index: 0,
    });
    module.data.push(DataSegment {
        offset: 100,
        bytes: vec![1, 2, 3],
    });
    let bytes = module.encode();
    wasmparser::validate(&bytes).expect("the module is valid");
    let mut operators = 0;
    for payload in wasmparser::Parser::new(0).parse_all(&bytes) {
        if let wasmparser::Payload::CodeSectionEntry(body) = payload.expect("a payload") {
            let mut reader = body.get_operators_reader().expect("operators");
            while !reader.eof() {
                reader.read().expect("an operator");
                operators += 1;
            }
        }
    }
    // Every instruction, and the final `end`.
    assert_eq!(operators, module.functions[0].body.len() + 1);
}
