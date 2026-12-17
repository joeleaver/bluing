//! Constructors: the ways a value of a type can be built, which patterns
//! test for. A column of patterns is analyzed by splitting its type's
//! constructors into groups that every pattern in the column either covers
//! entirely or not at all (as in rustc's `rustc_pattern_analysis`).

use std::cmp::{max, min};

use bluing_hir::VariantId;

/// A bound of an integer range, extended with infinities: the values of
/// `usize` and `isize` are not allowed to be observed, so a range up to
/// `usize::MAX` does not cover the type but one with no end does. Signed
/// values are biased (their sign bit flipped) so they order as `u128`s.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Bound {
    NegInfinity,
    Finite(u128),
    /// One past `u128::MAX`, as the end of a range that includes it.
    JustAfterMax,
    PosInfinity,
}

impl Bound {
    pub fn plus_one(self) -> Bound {
        match self {
            Bound::Finite(n) => n.checked_add(1).map_or(Bound::JustAfterMax, Bound::Finite),
            other => other,
        }
    }
}

/// The integers (or `char`s) in `lo..hi`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntRange {
    pub lo: Bound,
    pub hi: Bound,
}

impl IntRange {
    pub fn single(value: u128) -> IntRange {
        IntRange {
            lo: Bound::Finite(value),
            hi: Bound::Finite(value).plus_one(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.lo >= self.hi
    }

    fn is_subrange(&self, other: &IntRange) -> bool {
        other.lo <= self.lo && self.hi <= other.hi
    }

    fn intersection(&self, other: &IntRange) -> Option<IntRange> {
        let range = IntRange {
            lo: max(self.lo, other.lo),
            hi: min(self.hi, other.hi),
        };
        (!range.is_empty()).then_some(range)
    }

    /// Splits `self` into pieces each of which is inside or outside every
    /// range in `column`, and says whether some range covers it.
    fn split(&self, column: &[IntRange]) -> Vec<(bool, IntRange)> {
        // Each range in the column starts covering at `lo` and stops at `hi`.
        let mut boundaries: Vec<(Bound, i32)> = column
            .iter()
            .filter_map(|range| range.intersection(self))
            .flat_map(|range| [(range.lo, 1), (range.hi, -1)])
            .collect();
        boundaries.sort_by_key(|&(bound, _)| bound);
        let mut pieces = Vec::new();
        let mut start = self.lo;
        let mut count = 0;
        for (bound, delta) in boundaries {
            if bound != start {
                pieces.push((
                    count > 0,
                    IntRange {
                        lo: start,
                        hi: bound,
                    },
                ));
                start = bound;
            }
            count += delta;
        }
        if start != self.hi {
            pieces.push((
                count > 0,
                IntRange {
                    lo: start,
                    hi: self.hi,
                },
            ));
        }
        pieces
    }
}

/// The shape of an array or slice pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SliceKind {
    /// Exactly this many elements.
    FixedLen(usize),
    /// At least `prefix + suffix` elements, those patterns at the start and
    /// end.
    VarLen(usize, usize),
}

impl SliceKind {
    fn arity(self) -> usize {
        match self {
            SliceKind::FixedLen(len) => len,
            SliceKind::VarLen(prefix, suffix) => prefix + suffix,
        }
    }

    fn covers_length(self, len: usize) -> bool {
        match self {
            SliceKind::FixedLen(fixed) => fixed == len,
            SliceKind::VarLen(prefix, suffix) => prefix + suffix <= len,
        }
    }
}

/// An array (of length `array_len`) or slice constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slice {
    pub array_len: Option<usize>,
    pub kind: SliceKind,
}

impl Slice {
    pub fn new(array_len: Option<usize>, kind: SliceKind) -> Slice {
        let kind = match (array_len, kind) {
            // A variable-length pattern as long as the array is fixed.
            (Some(len), SliceKind::VarLen(prefix, suffix)) if prefix + suffix == len => {
                SliceKind::FixedLen(len)
            }
            _ => kind,
        };
        Slice { array_len, kind }
    }

    pub fn arity(&self) -> usize {
        self.kind.arity()
    }

    fn is_covered_by(&self, other: &Slice) -> bool {
        other.kind.covers_length(self.arity())
    }

    /// Splits the slices of all lengths (or the one array length) into
    /// groups that each pattern in `column` covers entirely or not at all:
    /// every length below the longest pattern on its own, and the rest as
    /// one variable-length slice.
    fn split(&self, column: &[Slice]) -> Vec<(bool, Slice)> {
        let mut max_slice = self.kind;
        // Every length at least this is covered by a variable-length pattern.
        let mut min_var_len = usize::MAX;
        let mut seen_fixed_lens = Vec::new();
        let smaller_lengths = match &mut max_slice {
            SliceKind::VarLen(max_prefix, max_suffix) => {
                // Above every fixed length seen; at least 1, so the empty
                // slice stays separate when the element type is empty.
                let mut fixed_len_upper_bound = 1;
                for slice in column {
                    match slice.kind {
                        SliceKind::FixedLen(len) => {
                            fixed_len_upper_bound = max(fixed_len_upper_bound, len + 1);
                            seen_fixed_lens.push(len);
                        }
                        SliceKind::VarLen(prefix, suffix) => {
                            *max_prefix = max(*max_prefix, prefix);
                            *max_suffix = max(*max_suffix, suffix);
                            min_var_len = min(min_var_len, prefix + suffix);
                        }
                    }
                }
                if let Some(delta) = fixed_len_upper_bound.checked_sub(*max_prefix + *max_suffix) {
                    *max_prefix += delta;
                }
                if let Some(len) = self.array_len
                    && max_slice.arity() >= len
                {
                    max_slice = SliceKind::FixedLen(len);
                }
                match self.array_len {
                    Some(_) => 0..0,
                    None => self.arity()..max_slice.arity(),
                }
            }
            SliceKind::FixedLen(arity) => {
                let arity = *arity;
                for slice in column {
                    match slice.kind {
                        SliceKind::FixedLen(len) if len == arity => seen_fixed_lens.push(len),
                        SliceKind::VarLen(prefix, suffix) if prefix + suffix <= arity => {
                            min_var_len = min(min_var_len, prefix + suffix);
                        }
                        _ => {}
                    }
                }
                0..0
            }
        };
        smaller_lengths
            .map(SliceKind::FixedLen)
            .chain(std::iter::once(max_slice))
            .map(|kind| {
                let arity = kind.arity();
                let seen = min_var_len <= arity || seen_fixed_lens.contains(&arity);
                (seen, Slice::new(self.array_len, kind))
            })
            .collect()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Ctor {
    Wildcard,
    /// An or-pattern; its fields are the alternatives.
    Or,
    /// The one constructor of a struct or tuple.
    Struct,
    Variant(VariantId),
    /// Dereferencing a reference.
    Ref,
    Bool(bool),
    IntRange(IntRange),
    Slice(Slice),
    /// A value of a type whose values cannot be listed (`str`, floats).
    /// Only a wildcard can cover the type, so these never take part in
    /// splitting.
    Opaque,
    /// While splitting: the constructors no pattern in the column has.
    Missing,
    /// While splitting: the values of a type that cannot be listed, as a
    /// missing constructor. Shown as `_`.
    NonExhaustive,
    /// While splitting: the only "constructor" of a type with none, which
    /// is reachable in a place that may hold an invalid value.
    Never,
}

impl Ctor {
    /// Whether every value this (split) constructor builds is matched by a
    /// pattern with constructor `other`.
    pub fn is_covered_by(&self, other: &Ctor) -> bool {
        match (self, other) {
            (_, Ctor::Wildcard) => true,
            (Ctor::Struct, Ctor::Struct) | (Ctor::Ref, Ctor::Ref) => true,
            (Ctor::Variant(a), Ctor::Variant(b)) => a == b,
            (Ctor::Bool(a), Ctor::Bool(b)) => a == b,
            (Ctor::IntRange(a), Ctor::IntRange(b)) => a.is_subrange(b),
            (Ctor::Slice(a), Ctor::Slice(b)) => a.is_covered_by(b),
            _ => false,
        }
    }
}

/// Every constructor of a type, for splitting.
pub enum CtorSet {
    /// Structs and tuples; `empty` if the type has no values.
    Struct {
        empty: bool,
    },
    /// An enum's variants, each with whether it has no values.
    Variants(Vec<(VariantId, bool)>),
    Ref,
    Bool,
    /// Integers or `char`s: one or two disjoint ranges.
    Integers(Vec<IntRange>),
    Slice {
        array_len: Option<usize>,
        element_is_empty: bool,
    },
    /// `!` and enums without variants.
    NoConstructors,
    /// Types whose values cannot be listed.
    Unlistable,
}

/// The constructors of a column, split: those some pattern has, those none
/// has, and those none has that build no values.
#[derive(Default)]
pub struct Split {
    pub present: Vec<Ctor>,
    pub missing: Vec<Ctor>,
    pub missing_empty: Vec<Ctor>,
}

impl CtorSet {
    /// Splits the type's constructors against the (non-wildcard) head
    /// constructors of a column.
    pub fn split(&self, heads: &[&Ctor]) -> Split {
        let mut split = Split::default();
        match self {
            CtorSet::Struct { empty } => {
                if !heads.is_empty() {
                    split.present.push(Ctor::Struct);
                } else if *empty {
                    split.missing_empty.push(Ctor::Struct);
                } else {
                    split.missing.push(Ctor::Struct);
                }
            }
            CtorSet::Ref => match heads.is_empty() {
                false => split.present.push(Ctor::Ref),
                true => split.missing.push(Ctor::Ref),
            },
            CtorSet::Variants(variants) => {
                for &(variant, empty) in variants {
                    let ctor = Ctor::Variant(variant);
                    if heads.contains(&&ctor) {
                        split.present.push(ctor);
                    } else if empty {
                        split.missing_empty.push(ctor);
                    } else {
                        split.missing.push(ctor);
                    }
                }
            }
            CtorSet::Bool => {
                for value in [false, true] {
                    let ctor = Ctor::Bool(value);
                    if heads.contains(&&ctor) {
                        split.present.push(ctor);
                    } else {
                        split.missing.push(ctor);
                    }
                }
            }
            CtorSet::Integers(ranges) => {
                let column: Vec<IntRange> = heads
                    .iter()
                    .filter_map(|ctor| match ctor {
                        Ctor::IntRange(range) => Some(*range),
                        _ => None,
                    })
                    .collect();
                for range in ranges {
                    for (seen, piece) in range.split(&column) {
                        let ctor = Ctor::IntRange(piece);
                        if seen {
                            split.present.push(ctor);
                        } else {
                            split.missing.push(ctor);
                        }
                    }
                }
            }
            CtorSet::Slice {
                array_len,
                element_is_empty,
            } => {
                let column: Vec<Slice> = heads
                    .iter()
                    .filter_map(|ctor| match ctor {
                        Ctor::Slice(slice) => Some(*slice),
                        _ => None,
                    })
                    .collect();
                let base = Slice::new(*array_len, SliceKind::VarLen(0, 0));
                for (seen, slice) in base.split(&column) {
                    let ctor = Ctor::Slice(slice);
                    if seen {
                        split.present.push(ctor);
                    } else if *element_is_empty && slice.arity() != 0 {
                        split.missing_empty.push(ctor);
                    } else {
                        split.missing.push(ctor);
                    }
                }
            }
            CtorSet::NoConstructors => split.missing_empty.push(Ctor::Never),
            CtorSet::Unlistable => split.missing.push(Ctor::NonExhaustive),
        }
        split
    }
}
