//! Interning, as rustc's `interpret/intern.rs`: once a constant, static or
//! promoted constant is evaluated, its value's memory and everything it
//! points to moves from the evaluation's memory to global memory. A
//! constant's memory and a static's are immutable (no type has interior
//! mutability yet); a mutable static's, and all it points to, stays
//! mutable. The value is then
//! checked to be valid; a pointer to memory that is gone is reported after
//! that, as rustc reports it.

use rustc_hash::FxHashSet;

use super::error::{EvalError, EvalResult};
use super::frame::Interp;
use super::memory::GlobalAlloc;
use super::place::Place;
use super::validity::Mode;
use super::value::{AllocId, Provenance};

/// What is being interned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InternKind {
    Constant,
    Static { is_mut: bool },
    Promoted,
}

impl InternKind {
    /// As rustc names it in messages.
    fn describe(self) -> &'static str {
        match self {
            InternKind::Constant => "constant",
            InternKind::Static { is_mut: false } => "static",
            InternKind::Static { is_mut: true } => "mutable static",
            InternKind::Promoted => "promoted",
        }
    }
}

/// Why interning could not finish.
enum InternError {
    /// A pointer to memory that is no longer live.
    Dangling,
    /// A pointer that may write to memory interned immutably (const
    /// checking rejects what would make one).
    BadMutablePointer,
}

impl Interp<'_, '_, '_> {
    /// Interns `ret`, the evaluated value, and checks that it is valid;
    /// returns its allocation.
    pub fn intern(&mut self, ret: &Place, kind: InternKind) -> EvalResult<AllocId> {
        let base = ret.ptr.provenance.expect("a value is in memory").alloc;
        let result = self.intern_recursive(base, kind);
        let mode = match kind {
            InternKind::Constant => Mode::Const,
            InternKind::Static { is_mut } => Mode::Static { is_mut },
            InternKind::Promoted => Mode::Promoted,
        };
        self.validate(ret, mode)?;
        match result {
            Ok(()) => Ok(base),
            Err(InternError::Dangling) => Err(EvalError::DanglingPointerInFinal(kind.describe())),
            Err(InternError::BadMutablePointer) => {
                Err(EvalError::MutablePointerInFinal(kind.describe()))
            }
        }
    }

    fn intern_recursive(&mut self, base: AllocId, kind: InternKind) -> Result<(), InternError> {
        let mutable = kind == InternKind::Static { is_mut: true };
        let is_static = matches!(kind, InternKind::Static { .. });
        let mut todo = self.intern_shallow(base, mutable)?;
        let mut just_interned: FxHashSet<AllocId> = FxHashSet::from_iter([base]);
        let mut bad_mutable_pointer = false;
        while let Some(provenance) = todo.pop() {
            let alloc = provenance.alloc;
            // A static may point to itself.
            if alloc == base && is_static {
                continue;
            }
            let is_global = self.is_global(alloc);
            // Memory interned immutably must only be pointed to through
            // shared references; pointers into other global memory do not
            // matter, it is interned already. A promoted constant may hold
            // `&mut []`, a mutable reference to immutable memory without
            // bytes; promotion makes sure nothing else is mutable.
            if kind != InternKind::Promoted && !mutable && !provenance.shared_ref {
                if is_global && !just_interned.contains(&alloc) {
                    continue;
                }
                let dangling = !is_global && !self.memory.allocs.contains_key(&alloc);
                if !dangling {
                    bad_mutable_pointer = true;
                }
            }
            if is_global {
                continue;
            }
            just_interned.insert(alloc);
            todo.extend(self.intern_shallow(alloc, mutable)?);
        }
        if bad_mutable_pointer {
            return Err(InternError::BadMutablePointer);
        }
        Ok(())
    }

    /// Moves local allocation `alloc` to global memory; returns the
    /// pointers in it.
    fn intern_shallow(
        &mut self,
        alloc: AllocId,
        mutable: bool,
    ) -> Result<Vec<Provenance>, InternError> {
        let mut allocation = self
            .memory
            .allocs
            .remove(&alloc)
            .ok_or(InternError::Dangling)?;
        if !mutable {
            allocation.mutable = false;
        }
        let pointers = allocation.provenance.values().copied().collect();
        self.ev
            .q
            .eval
            .globals
            .allocs
            .insert(alloc, GlobalAlloc::Memory(allocation));
        Ok(pointers)
    }

    /// Whether `alloc` is global memory (a static not evaluated yet is,
    /// but the static being evaluated is not).
    pub fn is_global(&self, alloc: AllocId) -> bool {
        !self.memory.allocs.contains_key(&alloc)
            && self.ev.q.eval.globals.allocs.contains_key(&alloc)
    }
}
