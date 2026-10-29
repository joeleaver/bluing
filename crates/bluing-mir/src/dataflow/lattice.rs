//! The domains of dataflow analyses, as rustc's `rustc_index::bit_set`
//! and `rustc_mir_dataflow::framework::lattice`: a dense bit set over an
//! index type, the join semilattice they form under union, and
//! `MaybeReachable`, a set that is not there at all until its block is
//! reached.

use std::marker::PhantomData;

use crate::mir::{BasicBlock, Local};

/// An index into a bit set or a vector of per-index data.
pub trait Idx: Copy + Eq {
    fn new(index: usize) -> Self;
    fn index(self) -> usize;
}

impl Idx for BasicBlock {
    fn new(index: usize) -> Self {
        BasicBlock(index as u32)
    }
    fn index(self) -> usize {
        self.0 as usize
    }
}

impl Idx for Local {
    fn new(index: usize) -> Self {
        Local(index as u32)
    }
    fn index(self) -> usize {
        self.0 as usize
    }
}

/// Defines an index type for the data dataflow computes.
macro_rules! index_type {
    ($(#[$attr:meta])* $name:ident) => {
        $(#[$attr])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
        pub struct $name(pub u32);

        impl $name {
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }

        impl $crate::dataflow::Idx for $name {
            fn new(index: usize) -> Self {
                $name(index as u32)
            }
            fn index(self) -> usize {
                self.0 as usize
            }
        }
    };
}
pub(crate) use index_type;

const WORD_BITS: usize = 64;

/// A set of indices below `domain_size`, one bit each.
#[derive(Clone, PartialEq, Eq)]
pub struct DenseBitSet<T> {
    domain_size: usize,
    words: Vec<u64>,
    marker: PhantomData<T>,
}

impl<T: Idx> DenseBitSet<T> {
    pub fn new_empty(domain_size: usize) -> Self {
        DenseBitSet {
            domain_size,
            words: vec![0; domain_size.div_ceil(WORD_BITS)],
            marker: PhantomData,
        }
    }

    pub fn new_filled(domain_size: usize) -> Self {
        let mut set = Self::new_empty(domain_size);
        set.insert_all();
        set
    }

    pub fn domain_size(&self) -> usize {
        self.domain_size
    }

    fn word_and_mask(&self, elem: T) -> (usize, u64) {
        let index = elem.index();
        assert!(
            index < self.domain_size,
            "{index} out of {}",
            self.domain_size
        );
        (index / WORD_BITS, 1 << (index % WORD_BITS))
    }

    pub fn contains(&self, elem: T) -> bool {
        let (word, mask) = self.word_and_mask(elem);
        self.words[word] & mask != 0
    }

    /// Adds `elem`; whether it was not there.
    pub fn insert(&mut self, elem: T) -> bool {
        let (word, mask) = self.word_and_mask(elem);
        let old = self.words[word];
        self.words[word] |= mask;
        old & mask == 0
    }

    /// Removes `elem`; whether it was there.
    pub fn remove(&mut self, elem: T) -> bool {
        let (word, mask) = self.word_and_mask(elem);
        let old = self.words[word];
        self.words[word] &= !mask;
        old & mask != 0
    }

    pub fn insert_all(&mut self) {
        self.words.fill(!0);
        self.clear_excess_bits();
    }

    pub fn clear(&mut self) {
        self.words.fill(0);
    }

    fn clear_excess_bits(&mut self) {
        let excess = self.domain_size % WORD_BITS;
        if excess != 0 {
            let last = self.words.len() - 1;
            self.words[last] &= (1 << excess) - 1;
        }
    }

    /// Adds every element of `other`; whether this changed the set.
    pub fn union(&mut self, other: &Self) -> bool {
        assert_eq!(self.domain_size, other.domain_size);
        let mut changed = false;
        for (word, &other) in self.words.iter_mut().zip(&other.words) {
            let new = *word | other;
            changed |= new != *word;
            *word = new;
        }
        changed
    }

    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&word| word == 0)
    }

    /// The elements, in increasing order.
    pub fn iter(&self) -> impl Iterator<Item = T> + '_ {
        (self.words.iter().enumerate()).flat_map(|(index, &word)| {
            let mut word = word;
            std::iter::from_fn(move || {
                if word == 0 {
                    return None;
                }
                let bit = word.trailing_zeros() as usize;
                word &= word - 1;
                Some(T::new(index * WORD_BITS + bit))
            })
        })
    }
}

impl<T: Idx + std::fmt::Debug> std::fmt::Debug for DenseBitSet<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

/// A partially ordered set with a least upper bound for each pair.
pub trait JoinSemiLattice: Eq {
    /// Makes `self` the least upper bound of `self` and `other`; whether
    /// `self` changed.
    fn join(&mut self, other: &Self) -> bool;
}

impl<T: Idx> JoinSemiLattice for DenseBitSet<T> {
    fn join(&mut self, other: &Self) -> bool {
        self.union(other)
    }
}

/// Adding (`gen_`) and removing (`kill`) elements of a set.
pub trait GenKill<T> {
    fn gen_(&mut self, elem: T);
    fn kill(&mut self, elem: T);

    fn gen_all(&mut self, elems: impl IntoIterator<Item = T>) {
        for elem in elems {
            self.gen_(elem);
        }
    }

    fn kill_all(&mut self, elems: impl IntoIterator<Item = T>) {
        for elem in elems {
            self.kill(elem);
        }
    }
}

impl<T: Idx> GenKill<T> for DenseBitSet<T> {
    fn gen_(&mut self, elem: T) {
        self.insert(elem);
    }

    fn kill(&mut self, elem: T) {
        self.remove(elem);
    }
}

/// A state that is nothing until the block it is in is reached: below
/// every reachable state, and unchanged by effects.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MaybeReachable<S> {
    Unreachable,
    Reachable(S),
}

impl<T: Idx> MaybeReachable<DenseBitSet<T>> {
    pub fn contains(&self, elem: T) -> bool {
        match self {
            MaybeReachable::Unreachable => false,
            MaybeReachable::Reachable(set) => set.contains(elem),
        }
    }
}

impl<T, S: GenKill<T>> GenKill<T> for MaybeReachable<S> {
    fn gen_(&mut self, elem: T) {
        if let MaybeReachable::Reachable(set) = self {
            set.gen_(elem);
        }
    }

    fn kill(&mut self, elem: T) {
        if let MaybeReachable::Reachable(set) = self {
            set.kill(elem);
        }
    }
}

impl<S: JoinSemiLattice + Clone> JoinSemiLattice for MaybeReachable<S> {
    fn join(&mut self, other: &Self) -> bool {
        match (&mut *self, other) {
            (_, MaybeReachable::Unreachable) => false,
            (MaybeReachable::Unreachable, _) => {
                *self = other.clone();
                true
            }
            (MaybeReachable::Reachable(this), MaybeReachable::Reachable(other)) => this.join(other),
        }
    }
}

/// A queue of distinct indices, first in first out (rustc's `WorkQueue`).
pub struct WorkQueue<T> {
    deque: std::collections::VecDeque<T>,
    set: DenseBitSet<T>,
}

impl<T: Idx> WorkQueue<T> {
    pub fn with_none(len: usize) -> Self {
        WorkQueue {
            deque: std::collections::VecDeque::with_capacity(len),
            set: DenseBitSet::new_empty(len),
        }
    }

    /// Adds `elem` at the back unless it is queued already.
    pub fn insert(&mut self, elem: T) -> bool {
        let new = self.set.insert(elem);
        if new {
            self.deque.push_back(elem);
        }
        new
    }

    pub fn pop(&mut self) -> Option<T> {
        let elem = self.deque.pop_front()?;
        self.set.remove(elem);
        Some(elem)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bit_sets_insert_remove_and_join() {
        let mut set: DenseBitSet<Local> = DenseBitSet::new_empty(130);
        assert!(set.insert(Local(0)));
        assert!(!set.insert(Local(0)));
        assert!(set.insert(Local(64)));
        assert!(set.insert(Local(129)));
        assert_eq!(
            set.iter().collect::<Vec<_>>(),
            [Local(0), Local(64), Local(129)]
        );
        assert!(set.remove(Local(64)));
        assert!(!set.contains(Local(64)));
        let mut other = DenseBitSet::new_empty(130);
        other.insert(Local(3));
        assert!(set.join(&other));
        assert!(!set.join(&other));
        assert_eq!(
            set.iter().collect::<Vec<_>>(),
            [Local(0), Local(3), Local(129)]
        );
    }

    #[test]
    fn a_filled_set_has_only_its_domain() {
        let set: DenseBitSet<Local> = DenseBitSet::new_filled(70);
        assert_eq!(set.iter().count(), 70);
        assert_eq!(set, {
            let mut all = DenseBitSet::new_empty(70);
            (0..70).for_each(|i| {
                all.insert(Local(i));
            });
            all
        });
    }

    #[test]
    fn unreachable_is_below_every_state() {
        let mut state: MaybeReachable<DenseBitSet<Local>> = MaybeReachable::Unreachable;
        state.gen_(Local(1));
        assert_eq!(state, MaybeReachable::Unreachable);
        let mut reached = DenseBitSet::new_empty(4);
        reached.insert(Local(2));
        assert!(state.join(&MaybeReachable::Reachable(reached.clone())));
        assert!(!state.join(&MaybeReachable::Unreachable));
        assert!(state.contains(Local(2)));
    }

    #[test]
    fn the_work_queue_is_first_in_first_out_without_repeats() {
        let mut queue: WorkQueue<Local> = WorkQueue::with_none(4);
        assert!(queue.insert(Local(2)));
        assert!(queue.insert(Local(1)));
        assert!(!queue.insert(Local(2)));
        assert_eq!(queue.pop(), Some(Local(2)));
        assert!(queue.insert(Local(2)));
        assert_eq!(queue.pop(), Some(Local(1)));
        assert_eq!(queue.pop(), Some(Local(2)));
        assert_eq!(queue.pop(), None);
    }
}
