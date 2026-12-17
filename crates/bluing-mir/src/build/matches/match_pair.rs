//! Taking a pattern apart into the tests its places need.

use std::rc::Rc;

use bluing_ty::layout::{int_bits, uint_bits};
use bluing_ty::ty::{AdtId, Const, TyKind};

use super::candidate::{
    Binding, FlatPat, MatchPairTree, PatConstKind, PatRange, PatternExtraData, SliceLenOp,
    SubpatternBindings, TestableCase,
};
use crate::build::Builder;
use crate::mir::{Place, PlaceElem};
use crate::thir::{ConstValue, Pat, PatKind};

impl FlatPat {
    pub(super) fn new(place: Place, pattern: &Pat, builder: &mut Builder<'_, '_>) -> FlatPat {
        let mut match_pairs = Vec::new();
        let mut extra_data = PatternExtraData {
            range: pattern.range,
            bindings: Vec::new(),
        };
        MatchPairTree::for_pattern(place, pattern, builder, &mut match_pairs, &mut extra_data);
        FlatPat {
            match_pairs,
            extra_data,
        }
    }
}

/// The places of the elements a slice or array pattern matches: those
/// after the `..` of a slice counted from its end.
fn prefix_slice_suffix<'p>(
    place: &Place,
    array_len: Option<u64>,
    prefix: &'p [Pat],
    slice: &'p Option<Box<Pat>>,
    suffix: &'p [Pat],
) -> Vec<(Place, &'p Pat)> {
    let prefix_len = prefix.len() as u64;
    let suffix_len = suffix.len() as u64;
    let (min_length, is_array) = match array_len {
        Some(len) => (len, true),
        None => (prefix_len + suffix_len, false),
    };
    let mut pairs = Vec::new();
    for (offset, pat) in (0u64..).zip(prefix) {
        let elem = PlaceElem::ConstantIndex {
            offset,
            min_length,
            from_end: false,
        };
        pairs.push((place.project(elem), pat));
    }
    if let Some(slice) = slice {
        let elem = PlaceElem::Subslice {
            from: prefix_len,
            to: if is_array {
                min_length - suffix_len
            } else {
                suffix_len
            },
            from_end: !is_array,
        };
        pairs.push((place.project(elem), &**slice));
    }
    for (offset_from_end, pat) in (1u64..).zip(suffix.iter().rev()) {
        let elem = PlaceElem::ConstantIndex {
            offset: if is_array {
                min_length - offset_from_end
            } else {
                offset_from_end
            },
            min_length,
            from_end: !is_array,
        };
        pairs.push((place.project(elem), pat));
    }
    pairs
}

impl MatchPairTree {
    /// Adds the tests `pattern` needs of `place` to `match_pairs`, and its
    /// bindings to `extra_data`.
    pub(super) fn for_pattern(
        place: Place,
        pattern: &Pat,
        builder: &mut Builder<'_, '_>,
        match_pairs: &mut Vec<MatchPairTree>,
        extra_data: &mut PatternExtraData,
    ) {
        let mut subpairs = Vec::new();
        let testable_case = match &pattern.kind {
            PatKind::Wild => None,
            PatKind::Error => unreachable!("MIR is built only when patterns have no errors"),
            PatKind::Or { pats } => {
                let pats: Vec<FlatPat> = pats
                    .iter()
                    .map(|pat| FlatPat::new(place.clone(), pat, builder))
                    .collect();
                if !pats[0].extra_data.bindings.is_empty() {
                    // The subcandidates hold the bindings.
                    extra_data.bindings.push(SubpatternBindings::FromOrPattern);
                }
                Some(TestableCase::Or { pats })
            }
            PatKind::Range { lo, hi, inclusive } => {
                let range = PatRange {
                    lo: lo.clone(),
                    hi: hi.clone(),
                    inclusive: *inclusive,
                    ty: pattern.ty,
                };
                if is_full_range(builder.cx.interner.kind(pattern.ty), &range) {
                    None
                } else {
                    Some(TestableCase::Range(Rc::new(range)))
                }
            }
            PatKind::Constant { value } => {
                let kind = match builder.cx.interner.kind(pattern.ty) {
                    TyKind::Bool => PatConstKind::Bool,
                    TyKind::Int(_) | TyKind::Uint(_) | TyKind::Char => PatConstKind::IntOrChar,
                    TyKind::Float(_) => PatConstKind::Float,
                    TyKind::Str => PatConstKind::String,
                    other => unreachable!("a constant pattern of type {other:?}"),
                };
                Some(TestableCase::Constant {
                    value: value.clone(),
                    kind,
                })
            }
            PatKind::Binding {
                local,
                mode,
                subpattern,
                ..
            } => {
                // The bindings of `x @ subpattern` are made before `x`'s,
                // for borrow checking: `let y @ S { f: z } = s;` copies
                // `s.f` into `z` before moving `s` into `y`.
                if let Some(subpattern) = subpattern {
                    MatchPairTree::for_pattern(
                        place.clone(),
                        subpattern,
                        builder,
                        &mut subpairs,
                        extra_data,
                    );
                }
                extra_data.bindings.push(SubpatternBindings::One(Binding {
                    range: pattern.range,
                    source: place.clone(),
                    var: *local,
                    mode: *mode,
                }));
                None
            }
            PatKind::Array {
                prefix,
                slice,
                suffix,
            } => {
                let TyKind::Array(_, Const::Value(len)) = *builder.cx.interner.kind(pattern.ty)
                else {
                    unreachable!("an array pattern on an array of known length")
                };
                for (subplace, subpattern) in
                    prefix_slice_suffix(&place, Some(len as u64), prefix, slice, suffix)
                {
                    MatchPairTree::for_pattern(
                        subplace,
                        subpattern,
                        builder,
                        &mut subpairs,
                        extra_data,
                    );
                }
                None
            }
            PatKind::Slice {
                prefix,
                slice,
                suffix,
            } => {
                for (subplace, subpattern) in
                    prefix_slice_suffix(&place, None, prefix, slice, suffix)
                {
                    MatchPairTree::for_pattern(
                        subplace,
                        subpattern,
                        builder,
                        &mut subpairs,
                        extra_data,
                    );
                }
                if prefix.is_empty() && slice.is_some() && suffix.is_empty() {
                    // `[..]` matches any length.
                    None
                } else {
                    Some(TestableCase::Slice {
                        len: (prefix.len() + suffix.len()) as u64,
                        op: if slice.is_some() {
                            SliceLenOp::GreaterOrEqual
                        } else {
                            SliceLenOp::Equal
                        },
                    })
                }
            }
            PatKind::Variant {
                variant,
                subpatterns,
                ..
            } => {
                let downcast = place.project(PlaceElem::Downcast(*variant));
                for field in subpatterns {
                    let subplace =
                        downcast.project(PlaceElem::Field(field.field, field.pattern.ty));
                    MatchPairTree::for_pattern(
                        subplace,
                        &field.pattern,
                        builder,
                        &mut subpairs,
                        extra_data,
                    );
                }
                let TyKind::Adt(AdtId::Enum(adt), _) = *builder.cx.interner.kind(pattern.ty) else {
                    unreachable!("a variant pattern on an enum")
                };
                // An enum with one variant needs no test.
                (builder.cx.hir.enums[adt].variants.len() > 1).then_some(TestableCase::Variant {
                    adt,
                    variant: *variant,
                })
            }
            PatKind::Leaf { subpatterns } => {
                for field in subpatterns {
                    let subplace = place.project(PlaceElem::Field(field.field, field.pattern.ty));
                    MatchPairTree::for_pattern(
                        subplace,
                        &field.pattern,
                        builder,
                        &mut subpairs,
                        extra_data,
                    );
                }
                None
            }
            PatKind::Deref { subpattern } => {
                MatchPairTree::for_pattern(
                    place.project(PlaceElem::Deref),
                    subpattern,
                    builder,
                    &mut subpairs,
                    extra_data,
                );
                None
            }
        };
        match testable_case {
            Some(testable_case) => match_pairs.push(MatchPairTree {
                place,
                testable_case,
                subpairs,
                pattern_range: pattern.range,
            }),
            // An irrefutable pattern needs no test; its subpatterns may.
            None => match_pairs.extend(subpairs),
        }
    }
}

/// Whether a range covers every value of its type (of an integer type or
/// `char`; for floats it is never known).
fn is_full_range(kind: &TyKind, range: &PatRange) -> bool {
    let (min, max) = match kind {
        TyKind::Char => (0, u128::from(u32::from(char::MAX))),
        TyKind::Int(int) => {
            let bits = int_bits(*int);
            let mask = if bits == 128 {
                u128::MAX
            } else {
                (1 << bits) - 1
            };
            (1 << (bits - 1), mask >> 1)
        }
        TyKind::Uint(uint) => {
            let bits = uint_bits(*uint);
            (
                0,
                if bits == 128 {
                    u128::MAX
                } else {
                    (1 << bits) - 1
                },
            )
        }
        _ => return false,
    };
    let bits = |value: &ConstValue| match value {
        ConstValue::Int(bits) => *bits,
        ConstValue::Char(c) => u128::from(u32::from(*c)),
        other => unreachable!("a range bound {other:?}"),
    };
    let lo_is_min = range.lo.as_ref().is_none_or(|lo| bits(lo) == min);
    let hi_is_max = match &range.hi {
        None => true,
        Some(hi) => range.inclusive && bits(hi) == max,
    };
    lo_is_min && hi_is_max
}
