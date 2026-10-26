//! Values the interpreter computes: scalars (integers, which include the
//! addresses of pointers without provenance, and pointers into
//! allocations), and immediates (a scalar, a pair of them, or nothing).

use std::fmt;

/// An allocation: a local or temporary of a frame, or global memory (a
/// constant's value, a static, a string literal, a function).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AllocId(pub u32);

impl fmt::Display for AllocId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "alloc{}", self.0)
    }
}

/// What a pointer may access: its allocation, and whether it may write
/// (`immutable` for pointers from shared references to types without
/// interior mutability and to global memory; `shared_ref` for pointers
/// from shared references, which a constant's final value may hold).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Provenance {
    pub alloc: AllocId,
    pub immutable: bool,
    pub shared_ref: bool,
}

impl Provenance {
    pub fn new(alloc: AllocId) -> Provenance {
        Provenance {
            alloc,
            immutable: false,
            shared_ref: false,
        }
    }

    pub fn as_immutable(self) -> Provenance {
        Provenance {
            immutable: true,
            shared_ref: true,
            ..self
        }
    }

    pub fn as_shared_ref(self) -> Provenance {
        Provenance {
            shared_ref: true,
            ..self
        }
    }
}

/// A pointer: an offset into an allocation, or (without provenance) an
/// address, through which no memory can be accessed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Pointer {
    pub provenance: Option<Provenance>,
    pub offset: u64,
}

impl Pointer {
    pub fn new(provenance: Provenance, offset: u64) -> Pointer {
        Pointer {
            provenance: Some(provenance),
            offset,
        }
    }

    pub fn from_addr(addr: u64) -> Pointer {
        Pointer {
            provenance: None,
            offset: addr,
        }
    }

    /// The pointer `bytes` further, wrapping around the address space.
    pub fn wrapping_offset(self, bytes: u64) -> Pointer {
        Pointer {
            offset: self.offset.wrapping_add(bytes) & u64::from(u32::MAX),
            ..self
        }
    }
}

impl fmt::Display for Pointer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(provenance) = self.provenance else {
            return write!(f, "{:#x}[noalloc]", self.offset);
        };
        write!(f, "{}", provenance.alloc)?;
        if self.offset > 0 {
            write!(f, "+{:#x}", self.offset)?;
        }
        if provenance.immutable {
            write!(f, "<imm>")?;
        }
        Ok(())
    }
}

/// A value of at most 16 bytes that fits in a register: an integer (or an
/// address), or a pointer with provenance (always 4 bytes).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Scalar {
    Int { bits: u128, size: u8 },
    Ptr(Pointer),
}

impl Scalar {
    pub fn from_uint(bits: u128, size: u64) -> Scalar {
        Scalar::Int {
            bits: bits & crate::interpret::util::mask(size),
            size: size as u8,
        }
    }

    pub fn from_int(value: i128, size: u64) -> Scalar {
        Scalar::from_uint(value as u128, size)
    }

    pub fn from_bool(value: bool) -> Scalar {
        Scalar::from_uint(u128::from(value), 1)
    }

    /// `ptr`: with provenance a pointer, else its address.
    pub fn from_pointer(ptr: Pointer) -> Scalar {
        match ptr.provenance {
            Some(_) => Scalar::Ptr(ptr),
            None => Scalar::from_uint(u128::from(ptr.offset), 4),
        }
    }

    pub fn size(self) -> u64 {
        match self {
            Scalar::Int { size, .. } => u64::from(size),
            Scalar::Ptr(_) => 4,
        }
    }

    /// The pointer this scalar is (an integer is an address).
    pub fn to_pointer(self) -> Pointer {
        match self {
            Scalar::Int { bits, .. } => Pointer::from_addr(bits as u64),
            Scalar::Ptr(ptr) => ptr,
        }
    }
}

/// A value read from or written to a place without going through memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Immediate {
    Scalar(Scalar),
    /// The two scalars of a scalar pair layout (or a wide pointer).
    ScalarPair(Scalar, Scalar),
    /// Nothing: a zero-sized value, or an uninitialized one.
    Uninit,
}
