//! A wasm module and its binary encoding: one memory, one table of
//! functions, globals, functions imported or defined, exports, and the
//! active element and data segments that fill the table and memory at
//! instantiation. Function types are made unique.

use super::encode::{Sink, uleb};
use super::instr::Instr;
use crate::abi::{ValType, WasmSig};

impl ValType {
    pub fn byte(self) -> u8 {
        match self {
            ValType::I32 => 0x7F,
            ValType::I64 => 0x7E,
            ValType::F32 => 0x7D,
            ValType::F64 => 0x7C,
        }
    }
}

/// A function imported from the host.
pub struct Import {
    pub module: String,
    pub name: String,
    pub ty: u32,
}

/// A function defined in the module.
pub struct Function {
    pub ty: u32,
    /// The locals after the parameters.
    pub locals: Vec<ValType>,
    /// The body, without its final `end`.
    pub body: Vec<Instr>,
    /// Shown in the `name` section.
    pub name: String,
}

pub struct Global {
    pub ty: ValType,
    pub mutable: bool,
    /// The initial value, a constant instruction.
    pub init: Instr,
}

#[derive(Clone, Copy)]
pub enum ExportKind {
    Func,
    Memory,
    Global,
}

pub struct Export {
    pub name: String,
    pub kind: ExportKind,
    pub index: u32,
}

/// Bytes placed in memory at instantiation.
pub struct DataSegment {
    pub offset: u32,
    pub bytes: Vec<u8>,
}

#[derive(Default)]
pub struct Module {
    pub types: Vec<WasmSig>,
    pub imports: Vec<Import>,
    pub functions: Vec<Function>,
    /// The table's functions from index 1, by function index (imports
    /// first): index 0 stays empty, so a function pointer is never 0.
    pub table: Vec<u32>,
    /// The memory's initial size, in 64 KiB pages.
    pub memory_pages: u32,
    pub globals: Vec<Global>,
    pub exports: Vec<Export>,
    pub data: Vec<DataSegment>,
}

impl Module {
    /// The index of the type `sig`, added if new.
    pub fn type_index(&mut self, sig: WasmSig) -> u32 {
        if let Some(index) = self.types.iter().position(|ty| *ty == sig) {
            return index as u32;
        }
        self.types.push(sig);
        (self.types.len() - 1) as u32
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Sink::default();
        out.extend(b"\0asm");
        out.extend(&1u32.to_le_bytes());

        let mut types = Sink::default();
        uleb(&mut types, self.types.len() as u64);
        for sig in &self.types {
            types.push(0x60);
            val_types(&mut types, &sig.params);
            val_types(&mut types, &sig.results);
        }
        out.section(1, &types);

        if !self.imports.is_empty() {
            let mut imports = Sink::default();
            uleb(&mut imports, self.imports.len() as u64);
            for import in &self.imports {
                imports.name(&import.module);
                imports.name(&import.name);
                imports.push(0x00);
                uleb(&mut imports, u64::from(import.ty));
            }
            out.section(2, &imports);
        }

        let mut functions = Sink::default();
        uleb(&mut functions, self.functions.len() as u64);
        for function in &self.functions {
            uleb(&mut functions, u64::from(function.ty));
        }
        out.section(3, &functions);

        // A table of functions, as big as its element segment after the
        // empty slot 0.
        let mut table = Sink::default();
        uleb(&mut table, 1);
        table.push(0x70);
        limits(&mut table, self.table.len() as u32 + 1);
        out.section(4, &table);

        let mut memory = Sink::default();
        uleb(&mut memory, 1);
        limits(&mut memory, self.memory_pages);
        out.section(5, &memory);

        if !self.globals.is_empty() {
            let mut globals = Sink::default();
            uleb(&mut globals, self.globals.len() as u64);
            for global in &self.globals {
                globals.push(global.ty.byte());
                globals.push(u8::from(global.mutable));
                global.init.encode(&mut globals);
                Instr::End.encode(&mut globals);
            }
            out.section(6, &globals);
        }

        if !self.exports.is_empty() {
            let mut exports = Sink::default();
            uleb(&mut exports, self.exports.len() as u64);
            for export in &self.exports {
                exports.name(&export.name);
                exports.push(match export.kind {
                    ExportKind::Func => 0x00,
                    ExportKind::Memory => 0x02,
                    ExportKind::Global => 0x03,
                });
                uleb(&mut exports, u64::from(export.index));
            }
            out.section(7, &exports);
        }

        if !self.table.is_empty() {
            let mut elements = Sink::default();
            uleb(&mut elements, 1);
            // Active, in table 0, at 1, of function indices.
            uleb(&mut elements, 0);
            Instr::I32Const(1).encode(&mut elements);
            Instr::End.encode(&mut elements);
            uleb(&mut elements, self.table.len() as u64);
            for &index in &self.table {
                uleb(&mut elements, u64::from(index));
            }
            out.section(9, &elements);
        }

        let mut code = Sink::default();
        uleb(&mut code, self.functions.len() as u64);
        for function in &self.functions {
            let mut body = Sink::default();
            // Locals, as runs of one type.
            let mut runs: Vec<(u32, ValType)> = Vec::new();
            for &local in &function.locals {
                match runs.last_mut() {
                    Some((count, ty)) if *ty == local => *count += 1,
                    _ => runs.push((1, local)),
                }
            }
            uleb(&mut body, runs.len() as u64);
            for (count, ty) in runs {
                uleb(&mut body, u64::from(count));
                body.push(ty.byte());
            }
            for instr in &function.body {
                instr.encode(&mut body);
            }
            Instr::End.encode(&mut body);
            uleb(&mut code, body.bytes.len() as u64);
            code.extend(&body.bytes);
        }
        out.section(10, &code);

        if !self.data.is_empty() {
            let mut data = Sink::default();
            uleb(&mut data, self.data.len() as u64);
            for segment in &self.data {
                // Active, in memory 0, at an offset.
                uleb(&mut data, 0);
                Instr::I32Const(segment.offset as i32).encode(&mut data);
                Instr::End.encode(&mut data);
                uleb(&mut data, segment.bytes.len() as u64);
                data.extend(&segment.bytes);
            }
            out.section(11, &data);
        }

        // The `name` section's function names.
        let mut names = Sink::default();
        names.name("name");
        let mut function_names = Sink::default();
        uleb(
            &mut function_names,
            (self.imports.len() + self.functions.len()) as u64,
        );
        let imported = self.imports.iter().map(|import| import.name.as_str());
        let defined = self.functions.iter().map(|function| function.name.as_str());
        for (index, name) in imported.chain(defined).enumerate() {
            uleb(&mut function_names, index as u64);
            function_names.name(name);
        }
        names.section(1, &function_names);
        out.section(0, &names);
        out.bytes
    }
}

fn val_types(sink: &mut Sink, tys: &[ValType]) {
    uleb(sink, tys.len() as u64);
    for ty in tys {
        sink.push(ty.byte());
    }
}

fn limits(sink: &mut Sink, min: u32) {
    sink.push(0x00);
    uleb(sink, u64::from(min));
}
