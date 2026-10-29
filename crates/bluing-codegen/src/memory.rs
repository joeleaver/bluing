//! Linear memory: the shadow stack first, growing down from its top,
//! which the `__stack_pointer` global holds (rustc links wasm32 with a
//! 1 MiB stack first); then each global allocation the code uses (a
//! static's memory, a constant's value, a string literal), placed when
//! first asked for, aligned. Pointers stored in them are relocated: to
//! their target's address plus the offset the bytes hold, or, for a
//! function, to its index in the table.

use rustc_hash::FxHashMap;

use bluing_mir::interpret::{AllocId, GlobalAlloc, Globals};

use crate::wasm::module::DataSegment;

/// The size of the shadow stack, at the start of memory.
pub const STACK_SIZE: u32 = 1 << 20;

/// wasm's page size.
pub const PAGE_SIZE: u32 = 1 << 16;

/// Where global memory goes, and what is in it.
pub struct MemoryLayout {
    addresses: FxHashMap<AllocId, u32>,
    /// The allocations placed, in order, to write out.
    placed: Vec<AllocId>,
    /// The end of what is placed.
    end: u32,
}

impl Default for MemoryLayout {
    fn default() -> Self {
        MemoryLayout {
            addresses: FxHashMap::default(),
            placed: Vec::new(),
            end: STACK_SIZE,
        }
    }
}

impl MemoryLayout {
    /// The address of global memory `alloc`, placed (with what it points
    /// to) if it is not yet. A function's allocation has no address: its
    /// pointers are table indices.
    pub fn address(&mut self, globals: &Globals, alloc: AllocId) -> u32 {
        if let Some(&address) = self.addresses.get(&alloc) {
            return address;
        }
        let Some(GlobalAlloc::Memory(memory)) = globals.allocs.get(&alloc) else {
            unreachable!("{alloc} is not evaluated memory")
        };
        let align = u32::try_from(memory.align).expect("an alignment fits wasm32");
        let size = u32::try_from(memory.size()).expect("evaluated memory fits wasm32");
        let address = self.end.next_multiple_of(align);
        self.end = address
            .checked_add(size)
            .expect("global memory fits wasm32's address space");
        self.addresses.insert(alloc, address);
        self.placed.push(alloc);
        // What it points to is placed too, for relocation.
        for target in memory.provenance.values().map(|p| p.alloc) {
            if !matches!(
                globals.allocs.get(&target),
                Some(GlobalAlloc::Function { .. })
            ) {
                self.address(globals, target);
            }
        }
        address
    }

    /// The data segments of everything placed, its pointers relocated:
    /// `function` gives the table index of a function's allocation.
    pub fn data(
        &self,
        globals: &Globals,
        function: &mut dyn FnMut(AllocId) -> u32,
    ) -> Vec<DataSegment> {
        let mut segments = Vec::new();
        for &alloc in &self.placed {
            let Some(GlobalAlloc::Memory(memory)) = globals.allocs.get(&alloc) else {
                unreachable!("placed memory is evaluated")
            };
            let mut bytes = memory.bytes.clone();
            // Bytes not initialized hold zeros.
            for (byte, &init) in bytes.iter_mut().zip(&memory.init) {
                if !init {
                    *byte = 0;
                }
            }
            for (&at, provenance) in &memory.provenance {
                let at = at as usize;
                let offset = u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4 bytes"));
                let target = provenance.alloc;
                let value = match globals.allocs.get(&target) {
                    Some(GlobalAlloc::Function { .. }) => function(target) + offset,
                    _ => self.addresses[&target] + offset,
                };
                bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
            }
            if !bytes.is_empty() {
                segments.push(DataSegment {
                    offset: self.addresses[&alloc],
                    bytes,
                });
            }
        }
        segments
    }

    /// The functions' allocations that what is placed points to, which
    /// its pointers become table indices of.
    pub fn functions_pointed_to(&self, globals: &Globals) -> Vec<AllocId> {
        let mut functions = Vec::new();
        for alloc in &self.placed {
            let Some(GlobalAlloc::Memory(memory)) = globals.allocs.get(alloc) else {
                unreachable!("placed memory is evaluated")
            };
            for provenance in memory.provenance.values() {
                if let Some(GlobalAlloc::Function { .. }) = globals.allocs.get(&provenance.alloc)
                    && !functions.contains(&provenance.alloc)
                {
                    functions.push(provenance.alloc);
                }
            }
        }
        functions
    }

    /// The memory's size in pages: the stack and everything placed.
    pub fn pages(&self) -> u32 {
        self.end.div_ceil(PAGE_SIZE)
    }
}
