//! Why an evaluation failed, with rustc's messages (E0080). Values in
//! messages are formatted when the error is made, as rustc formats them
//! (`u8::MAX`, `1_i32`).

use std::fmt;

use super::value::AllocId;

pub type EvalResult<T> = Result<T, EvalError>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalError {
    /// `lhs op rhs` overflows: the operator and its operands as text.
    Overflow {
        op: &'static str,
        lhs: String,
        rhs: String,
    },
    /// A shift by at least the width of the value.
    ShiftOverflow {
        left: bool,
        amount: String,
    },
    OverflowNeg(String),
    DivisionByZero(String),
    RemainderByZero(String),
    BoundsCheck {
        len: u64,
        index: u64,
    },
    /// Reading bytes `access` of `alloc`, of which `bad` (the first run)
    /// are not initialized.
    Uninit {
        alloc: AllocId,
        access: (u64, u64),
        bad: (u64, u64),
    },
    /// Using uninitialized data that was not read from memory.
    UninitData,
    PointerAsInt,
    PartialPointerOverwrite,
    PartialPointerRead,
    PartialPointerCopy,
    /// A pointer without provenance, at the address, accessed for `size`
    /// bytes.
    DanglingInt {
        addr: u64,
        size: u64,
    },
    OutOfBounds {
        alloc: AllocId,
        alloc_size: u64,
        offset: u64,
        size: u64,
    },
    UseAfterFree(AllocId),
    DeadLocal,
    AlignmentCheckFailed {
        has: u64,
        required: u64,
    },
    WriteToReadOnly(AllocId),
    WriteThroughImmutablePointer,
    ModifiedGlobal,
    ConstAccessesMutGlobal,
    RecursiveStatic,
    DerefFunctionPointer(AllocId),
    InvalidFunctionPointer(String),
    InvalidBool(u8),
    InvalidChar(u32),
    /// A tag no variant has, as rustc prints it (`0x02`).
    InvalidTag(String),
    UninhabitedEnumVariantWritten,
    /// The fields written say another variant than the one encoded in a
    /// niche of them: the enum type.
    InvalidNichedEnumVariantWritten(String),
    ExposePointer,
    UninhabitedEnumVariantRead,
    Unreachable,
    PointerArithmetic,
    /// Values of the type are too big for wasm32.
    SizeOverflow(String),
    /// The final value is not valid for its type: the value's type, where
    /// in it, and why.
    Validity {
        ty: String,
        path: String,
        message: String,
    },
    /// The final value points to memory no longer live: what the value is
    /// of (`constant`, `static`).
    DanglingPointerInFinal(&'static str),
    /// The final value has a pointer that may write to immutable memory.
    MutablePointerInFinal(&'static str),
    /// A constant or static that needs itself to be evaluated (E0391).
    Cycle(String),
    /// A constant used failed to evaluate; that was reported there.
    ErroneousConstant,
    /// The `long_running_const_eval` lint stopped the evaluation; it was
    /// reported.
    StoppedByLint,
    /// What Bluing cannot evaluate yet.
    NotYetSupported(String),
    /// Using memory that is no longer live, which may be a temporary rustc
    /// promotes to global memory (`&3` lives as long as the program).
    /// Until Bluing promotes (step 4 of constant evaluation in DESIGN.md),
    /// this is not supported yet rather than the error it holds.
    MaybePromoted(Box<EvalError>),
}

impl EvalError {
    /// `self`, an error using memory no longer live.
    pub fn freed(self) -> EvalError {
        EvalError::MaybePromoted(Box::new(self))
    }
}

impl fmt::Display for EvalError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvalError::Overflow { op, lhs, rhs } => {
                write!(
                    f,
                    "attempt to compute `{lhs} {op} {rhs}`, which would overflow"
                )
            }
            EvalError::ShiftOverflow { left, amount } => write!(
                f,
                "attempt to shift {} by `{amount}`, which would overflow",
                if *left { "left" } else { "right" }
            ),
            EvalError::OverflowNeg(value) => {
                write!(f, "attempt to negate `{value}`, which would overflow")
            }
            EvalError::DivisionByZero(value) => write!(f, "attempt to divide `{value}` by zero"),
            EvalError::RemainderByZero(value) => write!(
                f,
                "attempt to calculate the remainder of `{value}` with a divisor of zero"
            ),
            EvalError::BoundsCheck { len, index } => write!(
                f,
                "index out of bounds: the length is {len} but the index is {index}"
            ),
            EvalError::Uninit { alloc, access, bad } => write!(
                f,
                "reading memory at {alloc}[{:#x}..{:#x}], but memory is uninitialized at \
                 [{:#x}..{:#x}], and this operation requires initialized memory",
                access.0, access.1, bad.0, bad.1
            ),
            EvalError::UninitData => write!(
                f,
                "using uninitialized data, but this operation requires initialized memory"
            ),
            EvalError::PointerAsInt => write!(f, "unable to turn pointer into integer"),
            EvalError::PartialPointerOverwrite => {
                write!(f, "unable to overwrite parts of a pointer in memory")
            }
            EvalError::PartialPointerRead => {
                write!(f, "unable to read parts of a pointer from memory")
            }
            EvalError::PartialPointerCopy => write!(f, "unable to copy parts of a pointer"),
            EvalError::DanglingInt { addr: 0, size } => write!(
                f,
                "memory access failed: attempting to access {} byte{}, but got null pointer",
                size,
                if *size == 1 { "" } else { "s" }
            ),
            EvalError::DanglingInt { addr, size } => write!(
                f,
                "memory access failed: attempting to access {} byte{}, but got {addr:#x}[noalloc] \
                 which is a dangling pointer (it has no provenance)",
                size,
                if *size == 1 { "" } else { "s" }
            ),
            EvalError::OutOfBounds {
                alloc,
                alloc_size,
                offset,
                size,
            } => write!(
                f,
                "memory access failed: attempting to access {} byte{}, but got {alloc}+{offset:#x} \
                 which is at or beyond the end of the allocation of size {alloc_size} byte{}",
                size,
                if *size == 1 { "" } else { "s" },
                if *alloc_size == 1 { "" } else { "s" }
            ),
            EvalError::UseAfterFree(alloc) => write!(
                f,
                "memory access failed: {alloc} has been freed, so this pointer is dangling"
            ),
            EvalError::DeadLocal => write!(f, "accessing a dead local variable"),
            EvalError::AlignmentCheckFailed { has, required } => write!(
                f,
                "accessing memory based on pointer with alignment {has}, but alignment {required} \
                 is required"
            ),
            EvalError::WriteToReadOnly(alloc) => write!(f, "writing to {alloc} which is read-only"),
            EvalError::WriteThroughImmutablePointer => write!(
                f,
                "writing through a pointer that was derived from a shared (immutable) reference"
            ),
            EvalError::ModifiedGlobal => write!(
                f,
                "modifying a static's initial value from another static's initializer"
            ),
            EvalError::ConstAccessesMutGlobal => {
                write!(f, "constant accesses mutable global memory")
            }
            EvalError::RecursiveStatic => write!(
                f,
                "encountered static that tried to access itself during initialization"
            ),
            EvalError::DerefFunctionPointer(alloc) => {
                write!(f, "accessing {alloc} which contains a function")
            }
            EvalError::InvalidFunctionPointer(ptr) => write!(
                f,
                "using {ptr} as function pointer but it does not point to a function"
            ),
            EvalError::InvalidBool(value) => write!(
                f,
                "interpreting an invalid 8-bit value as a bool: 0x{value:02x}"
            ),
            EvalError::InvalidChar(value) => write!(
                f,
                "interpreting an invalid 32-bit value as a char: 0x{value:08x}"
            ),
            EvalError::InvalidTag(tag) => write!(f, "enum value has invalid tag: {tag}"),
            EvalError::UninhabitedEnumVariantWritten => {
                write!(f, "writing discriminant of an uninhabited enum variant")
            }
            EvalError::UninhabitedEnumVariantRead => {
                write!(f, "read discriminant of an uninhabited enum variant")
            }
            EvalError::InvalidNichedEnumVariantWritten(ty) => write!(
                f,
                "trying to set discriminant of a {ty} to the niched variant, but the value does \
                 not match"
            ),
            EvalError::ExposePointer => {
                write!(f, "exposing pointers is not possible at compile-time")
            }
            EvalError::Unreachable => write!(f, "entering unreachable code"),
            EvalError::PointerArithmetic => write!(
                f,
                "pointer arithmetic or comparison is not supported at compile-time"
            ),
            EvalError::SizeOverflow(ty) => write!(
                f,
                "values of the type `{ty}` are too big for the target architecture"
            ),
            EvalError::Validity { ty, path, message } if path.is_empty() => {
                write!(f, "constructing invalid value of type {ty}: {message}")
            }
            EvalError::Validity { ty, path, message } => {
                write!(
                    f,
                    "constructing invalid value of type {ty}: at {path}, {message}"
                )
            }
            EvalError::DanglingPointerInFinal(kind) => {
                write!(f, "encountered dangling pointer in final value of {kind}")
            }
            EvalError::MutablePointerInFinal(kind) => {
                write!(f, "encountered mutable pointer in final value of {kind}")
            }
            EvalError::Cycle(what) => write!(f, "cycle detected when evaluating {what}"),
            EvalError::ErroneousConstant => write!(f, "erroneous constant encountered"),
            EvalError::StoppedByLint => write!(f, "constant evaluation is taking a long time"),
            EvalError::NotYetSupported(what) => write!(f, "{what} is not supported yet"),
            EvalError::MaybePromoted(error) => write!(
                f,
                "{error}; the memory may be a temporary rustc promotes to live as long as the \
                 program, and promotion is not supported yet"
            ),
        }
    }
}
