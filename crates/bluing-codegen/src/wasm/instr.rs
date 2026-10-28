//! wasm instructions and their binary encoding.

use super::encode::{Sink, sleb, uleb};
use super::num::{Num, TruncSat};
use crate::abi::ValType;

/// What a block, loop or `if` takes and gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockType {
    Empty,
    Value(ValType),
    /// A function type's index, for several values (multi-value).
    Func(u32),
}

/// A memory access's alignment (as a power of two) and offset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemArg {
    pub align: u32,
    pub offset: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Load {
    I32 = 0x28,
    I64 = 0x29,
    F32 = 0x2A,
    F64 = 0x2B,
    I32U8S = 0x2C,
    I32U8U = 0x2D,
    I32U16S = 0x2E,
    I32U16U = 0x2F,
    I64U8S = 0x30,
    I64U8U = 0x31,
    I64U16S = 0x32,
    I64U16U = 0x33,
    I64U32S = 0x34,
    I64U32U = 0x35,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Store {
    I32 = 0x36,
    I64 = 0x37,
    F32 = 0x38,
    F64 = 0x39,
    I32U8 = 0x3A,
    I32U16 = 0x3B,
    I64U8 = 0x3C,
    I64U16 = 0x3D,
    I64U32 = 0x3E,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Instr {
    Unreachable,
    Nop,
    Block(BlockType),
    Loop(BlockType),
    If(BlockType),
    Else,
    End,
    Br(u32),
    BrIf(u32),
    BrTable(Vec<u32>, u32),
    Return,
    Call(u32),
    /// A call through the table, of a function of the type.
    CallIndirect(u32),
    Drop,
    Select,
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    GlobalGet(u32),
    GlobalSet(u32),
    Load(Load, MemArg),
    Store(Store, MemArg),
    MemorySize,
    MemoryGrow,
    I32Const(i32),
    I64Const(i64),
    /// An `f32` by its bits, so NaNs keep theirs.
    F32Const(u32),
    F64Const(u64),
    Num(Num),
    TruncSat(TruncSat),
    MemoryCopy,
    MemoryFill,
}

impl BlockType {
    fn encode(self, sink: &mut Sink) {
        match self {
            BlockType::Empty => sink.push(0x40),
            BlockType::Value(ty) => sink.push(ty.byte()),
            BlockType::Func(index) => sleb(sink, i64::from(index)),
        }
    }
}

impl Instr {
    pub fn encode(&self, sink: &mut Sink) {
        match self {
            Instr::Unreachable => sink.push(0x00),
            Instr::Nop => sink.push(0x01),
            Instr::Block(ty) => {
                sink.push(0x02);
                ty.encode(sink);
            }
            Instr::Loop(ty) => {
                sink.push(0x03);
                ty.encode(sink);
            }
            Instr::If(ty) => {
                sink.push(0x04);
                ty.encode(sink);
            }
            Instr::Else => sink.push(0x05),
            Instr::End => sink.push(0x0B),
            Instr::Br(depth) => {
                sink.push(0x0C);
                uleb(sink, u64::from(*depth));
            }
            Instr::BrIf(depth) => {
                sink.push(0x0D);
                uleb(sink, u64::from(*depth));
            }
            Instr::BrTable(depths, default) => {
                sink.push(0x0E);
                uleb(sink, depths.len() as u64);
                for &depth in depths {
                    uleb(sink, u64::from(depth));
                }
                uleb(sink, u64::from(*default));
            }
            Instr::Return => sink.push(0x0F),
            Instr::Call(index) => {
                sink.push(0x10);
                uleb(sink, u64::from(*index));
            }
            Instr::CallIndirect(ty) => {
                sink.push(0x11);
                uleb(sink, u64::from(*ty));
                // Table 0.
                sink.push(0x00);
            }
            Instr::Drop => sink.push(0x1A),
            Instr::Select => sink.push(0x1B),
            Instr::LocalGet(index) => op_index(sink, 0x20, *index),
            Instr::LocalSet(index) => op_index(sink, 0x21, *index),
            Instr::LocalTee(index) => op_index(sink, 0x22, *index),
            Instr::GlobalGet(index) => op_index(sink, 0x23, *index),
            Instr::GlobalSet(index) => op_index(sink, 0x24, *index),
            Instr::Load(load, arg) => {
                sink.push(*load as u8);
                memarg(sink, *arg);
            }
            Instr::Store(store, arg) => {
                sink.push(*store as u8);
                memarg(sink, *arg);
            }
            Instr::MemorySize => sink.extend(&[0x3F, 0x00]),
            Instr::MemoryGrow => sink.extend(&[0x40, 0x00]),
            Instr::I32Const(value) => {
                sink.push(0x41);
                sleb(sink, i64::from(*value));
            }
            Instr::I64Const(value) => {
                sink.push(0x42);
                sleb(sink, *value);
            }
            Instr::F32Const(bits) => {
                sink.push(0x43);
                sink.extend(&bits.to_le_bytes());
            }
            Instr::F64Const(bits) => {
                sink.push(0x44);
                sink.extend(&bits.to_le_bytes());
            }
            Instr::Num(num) => sink.push(*num as u8),
            Instr::TruncSat(op) => {
                sink.push(0xFC);
                uleb(sink, *op as u64);
            }
            Instr::MemoryCopy => {
                sink.push(0xFC);
                uleb(sink, 10);
                // From and to memory 0.
                sink.extend(&[0x00, 0x00]);
            }
            Instr::MemoryFill => {
                sink.push(0xFC);
                uleb(sink, 11);
                sink.push(0x00);
            }
        }
    }
}

fn op_index(sink: &mut Sink, op: u8, index: u32) {
    sink.push(op);
    uleb(sink, u64::from(index));
}

fn memarg(sink: &mut Sink, arg: MemArg) {
    uleb(sink, u64::from(arg.align));
    uleb(sink, u64::from(arg.offset));
}
