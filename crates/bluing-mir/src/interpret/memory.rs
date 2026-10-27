//! Memory: allocations of bytes, each byte initialized or not, with the
//! provenance of the pointers stored in them, as rustc's `Allocation`.
//! Memory local to an evaluation (its frames' locals and temporaries)
//! and global memory (constants' values, statics, string literals,
//! functions) are kept apart: global memory outlives each evaluation.

use std::collections::BTreeMap;

use rustc_hash::FxHashMap;

use bluing_hir::StaticId;
use bluing_ty::ty::{CallableId, Substs};

use super::error::{EvalError, EvalResult};
use super::value::{AllocId, Pointer, Provenance, Scalar};

/// The size of a pointer, in bytes.
pub const POINTER_SIZE: u64 = 4;

/// Bytes of memory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Allocation {
    pub bytes: Vec<u8>,
    /// Whether each byte is initialized.
    pub init: Vec<bool>,
    /// The provenance of each pointer stored in the allocation, at the
    /// offset where it starts.
    pub provenance: BTreeMap<u64, Provenance>,
    pub align: u64,
    pub mutable: bool,
}

impl Allocation {
    pub fn uninit(size: u64, align: u64) -> Allocation {
        Allocation {
            bytes: vec![0; size as usize],
            init: vec![false; size as usize],
            provenance: BTreeMap::new(),
            align,
            mutable: true,
        }
    }

    /// Initialized, immutable bytes.
    pub fn from_bytes(bytes: Vec<u8>, align: u64) -> Allocation {
        Allocation {
            init: vec![true; bytes.len()],
            bytes,
            provenance: BTreeMap::new(),
            align,
            mutable: false,
        }
    }

    pub fn size(&self) -> u64 {
        self.bytes.len() as u64
    }

    /// The pointers overlapping `offset..offset + size`, by where they
    /// start.
    fn overlapping_pointers(&self, offset: u64, size: u64) -> Vec<u64> {
        if self.provenance.is_empty() {
            return Vec::new();
        }
        let start = offset.saturating_sub(POINTER_SIZE - 1);
        self.provenance
            .range(start..offset + size)
            .map(|(&at, _)| at)
            .collect()
    }

    /// Reads `size` bytes at `offset` as a scalar (little-endian). A
    /// pointer read whole keeps its provenance; reading part of one, or
    /// one as part of a larger integer, cannot be done at compile time.
    pub fn read_scalar(&self, alloc: AllocId, offset: u64, size: u64) -> EvalResult<Scalar> {
        let range = offset as usize..(offset + size) as usize;
        if let Some(start) = range.clone().find(|&index| !self.init[index]) {
            let end = (start..range.end)
                .find(|&index| self.init[index])
                .unwrap_or(range.end);
            return Err(EvalError::Uninit {
                alloc,
                access: (offset, offset + size),
                bad: (start as u64, end as u64),
            });
        }
        let mut bits: u128 = 0;
        for (index, &byte) in self.bytes[range].iter().enumerate() {
            bits |= u128::from(byte) << (index * 8);
        }
        let pointers = self.overlapping_pointers(offset, size);
        match pointers.as_slice() {
            [] => Ok(Scalar::from_uint(bits, size)),
            [at] if *at == offset && size == POINTER_SIZE => {
                Ok(Scalar::Ptr(Pointer::new(self.provenance[at], bits as u64)))
            }
            pointers
                if pointers
                    .iter()
                    .any(|&at| at < offset || at + POINTER_SIZE > offset + size) =>
            {
                Err(EvalError::PartialPointerRead)
            }
            _ => Err(EvalError::PointerAsInt),
        }
    }

    /// Writes `scalar` at `offset`, replacing what was there.
    pub fn write_scalar(&mut self, offset: u64, scalar: Scalar) -> EvalResult<()> {
        let size = scalar.size();
        self.clear_provenance(offset, size)?;
        let bits = match scalar {
            Scalar::Int { bits, .. } => bits,
            Scalar::Ptr(ptr) => {
                let provenance = ptr.provenance.expect("a pointer scalar has provenance");
                self.provenance.insert(offset, provenance);
                u128::from(ptr.offset)
            }
        };
        for index in 0..size {
            let at = (offset + index) as usize;
            self.bytes[at] = (bits >> (index * 8)) as u8;
            self.init[at] = true;
        }
        Ok(())
    }

    /// Makes `offset..offset + size` uninitialized.
    pub fn write_uninit(&mut self, offset: u64, size: u64) -> EvalResult<()> {
        self.clear_provenance(offset, size)?;
        for at in offset..offset + size {
            self.init[at as usize] = false;
        }
        Ok(())
    }

    /// Forgets the pointers in `offset..offset + size`; overwriting part of
    /// one cannot be done at compile time.
    fn clear_provenance(&mut self, offset: u64, size: u64) -> EvalResult<()> {
        for at in self.overlapping_pointers(offset, size) {
            if at < offset || at + POINTER_SIZE > offset + size {
                return Err(EvalError::PartialPointerOverwrite);
            }
            self.provenance.remove(&at);
        }
        Ok(())
    }

    /// The bytes, initialization and pointers of `offset..offset + size`.
    pub fn read_range(&self, offset: u64, size: u64) -> EvalResult<Range> {
        for at in self.overlapping_pointers(offset, size) {
            if at < offset || at + POINTER_SIZE > offset + size {
                return Err(EvalError::PartialPointerCopy);
            }
        }
        let range = offset as usize..(offset + size) as usize;
        Ok(Range {
            bytes: self.bytes[range.clone()].to_vec(),
            init: self.init[range].to_vec(),
            provenance: self
                .provenance
                .range(offset..offset + size)
                .map(|(&at, &provenance)| (at - offset, provenance))
                .collect(),
        })
    }

    /// Writes `range` at `offset`.
    pub fn write_range(&mut self, offset: u64, range: &Range) -> EvalResult<()> {
        let size = range.bytes.len() as u64;
        self.clear_provenance(offset, size)?;
        let at = offset as usize;
        self.bytes[at..at + range.bytes.len()].copy_from_slice(&range.bytes);
        self.init[at..at + range.init.len()].copy_from_slice(&range.init);
        for (&relative, &provenance) in &range.provenance {
            self.provenance.insert(offset + relative, provenance);
        }
        Ok(())
    }
}

/// Bytes copied from an allocation.
#[derive(Clone, Debug)]
pub struct Range {
    pub bytes: Vec<u8>,
    pub init: Vec<bool>,
    /// Pointers, by offset in the range.
    pub provenance: BTreeMap<u64, Provenance>,
}

/// What a global allocation is.
#[derive(Clone, Debug)]
pub enum GlobalAlloc {
    Memory(Allocation),
    /// A function, which pointers to it call; its bytes cannot be
    /// accessed.
    Function {
        callable: CallableId,
        substs: Substs,
    },
    /// A static not evaluated yet; once it is, its memory.
    Static(StaticId),
}

/// Memory that outlives each evaluation, and where new allocations get
/// their ids.
#[derive(Default)]
pub struct Globals {
    pub allocs: FxHashMap<AllocId, GlobalAlloc>,
    next: u32,
    statics: FxHashMap<StaticId, AllocId>,
    functions: FxHashMap<(CallableId, Substs), AllocId>,
}

impl Globals {
    pub fn fresh_id(&mut self) -> AllocId {
        self.next += 1;
        AllocId(self.next)
    }

    /// A new global allocation.
    pub fn insert(&mut self, alloc: Allocation) -> AllocId {
        let id = self.fresh_id();
        self.allocs.insert(id, GlobalAlloc::Memory(alloc));
        id
    }

    /// The allocation of static `id`, evaluated or not.
    pub fn static_alloc(&mut self, id: StaticId) -> AllocId {
        if let Some(&alloc) = self.statics.get(&id) {
            return alloc;
        }
        let alloc = self.fresh_id();
        self.allocs.insert(alloc, GlobalAlloc::Static(id));
        self.statics.insert(id, alloc);
        alloc
    }

    /// The static whose memory `alloc` is, if it is one.
    pub fn static_of(&self, alloc: AllocId) -> Option<StaticId> {
        self.statics
            .iter()
            .find(|&(_, &other)| other == alloc)
            .map(|(&id, _)| id)
    }

    /// The integer global memory `alloc` holds (all of it, little-endian),
    /// if it is one: initialized bytes, no pointer, no more than 16.
    pub fn read_scalar_bits(&self, alloc: AllocId) -> Option<u128> {
        let Some(GlobalAlloc::Memory(memory)) = self.allocs.get(&alloc) else {
            return None;
        };
        let is_int = memory.bytes.len() <= 16
            && memory.init.iter().all(|&init| init)
            && memory.provenance.is_empty();
        is_int.then(|| {
            (memory.bytes.iter().rev()).fold(0, |bits, &byte| bits << 8 | u128::from(byte))
        })
    }

    /// The allocation pointers to function `callable` point to.
    pub fn function_alloc(&mut self, callable: CallableId, substs: Substs) -> AllocId {
        if let Some(&alloc) = self.functions.get(&(callable, substs)) {
            return alloc;
        }
        let alloc = self.fresh_id();
        self.allocs
            .insert(alloc, GlobalAlloc::Function { callable, substs });
        self.functions.insert((callable, substs), alloc);
        alloc
    }
}

/// Memory local to one evaluation: allocations that are live, by id.
#[derive(Default)]
pub struct Memory {
    pub allocs: FxHashMap<AllocId, Allocation>,
}
