//! Sorting candidates by the outcome of a test: which ones it may match
//! for each outcome, and what it leaves for them to test.

use std::cmp::Ordering;

use bluing_ty::layout::int_bits;
use bluing_ty::ty::{FloatTy, TyKind};

use super::candidate::{
    Candidate, PatConstKind, PatRange, SliceLenOp, Test, TestBranch, TestKind, TestableCase,
};
use crate::build::Builder;
use crate::mir::Place;
use crate::thir::ConstValue;

/// The candidates a test sorts, by outcome (in the order the outcomes
/// were found), and the rest, which the test does not concern.
pub(super) struct PartitionedCandidates<'b, 'c> {
    pub(super) target_candidates: Vec<(TestBranch, Vec<&'b mut Candidate>)>,
    pub(super) remaining_candidates: &'b mut [&'c mut Candidate],
}

impl Builder<'_, '_> {
    /// Sorts the candidates from the first on until one the test does not
    /// concern.
    pub(super) fn partition_candidates_into_buckets<'b, 'c>(
        &mut self,
        match_place: &Place,
        test: &Test,
        mut candidates: &'b mut [&'c mut Candidate],
    ) -> PartitionedCandidates<'b, 'c> {
        let mut target_candidates: Vec<(TestBranch, Vec<&'b mut Candidate>)> = Vec::new();
        let total = candidates.len();
        while let Some(candidate) = candidates.first_mut() {
            let Some(branch) =
                self.choose_bucket_for_candidate(match_place, test, candidate, &target_candidates)
            else {
                break;
            };
            let (candidate, rest) = candidates.split_first_mut().expect("checked above");
            match target_candidates.iter_mut().find(|(b, _)| *b == branch) {
                Some((_, bucket)) => bucket.push(candidate),
                None => target_candidates.push((branch, vec![candidate])),
            }
            candidates = rest;
        }
        assert!(total > candidates.len(), "the first candidate is tested");
        PartitionedCandidates {
            target_candidates,
            remaining_candidates: candidates,
        }
    }

    /// The outcome of `test` for which `candidate` may match, if only one.
    /// A match pair the outcome settles is replaced by its subpairs.
    fn choose_bucket_for_candidate(
        &mut self,
        test_place: &Place,
        test: &Test,
        candidate: &mut Candidate,
        prior_candidates: &[(TestBranch, Vec<&mut Candidate>)],
    ) -> Option<TestBranch> {
        let (pair_index, pair) = candidate
            .match_pairs
            .iter()
            .enumerate()
            .find(|(_, pair)| pair.place == *test_place)?;
        let fully_matched;
        let branch = match (&test.kind, &pair.testable_case) {
            (TestKind::Switch { adt: tested }, TestableCase::Variant { adt, variant }) => {
                assert_eq!(adt, tested);
                fully_matched = true;
                Some(TestBranch::Variant(*variant))
            }
            (
                TestKind::SwitchInt,
                TestableCase::Constant {
                    value,
                    kind: PatConstKind::IntOrChar,
                },
            ) => {
                // A candidate may match for one outcome only: a range in
                // the failure bucket that contains the value forbids it.
                let ty = test_place_ty(self, test_place);
                let conflicts = prior_candidates
                    .iter()
                    .filter(|(branch, _)| *branch == TestBranch::Failure)
                    .flat_map(|(_, candidates)| candidates.iter())
                    .any(|candidate| {
                        candidate.match_pairs.iter().any(|pair| {
                            pair.place == *test_place
                                && pair.testable_case.as_range().is_some_and(|range| {
                                    !matches!(range_contains(range, value, &ty), Some(false))
                                })
                        })
                    });
                if conflicts {
                    fully_matched = false;
                    None
                } else {
                    fully_matched = true;
                    Some(TestBranch::Constant(value.clone()))
                }
            }
            (TestKind::SwitchInt, TestableCase::Range(range)) => {
                // Only for failure, when the range holds none of the values
                // switched on.
                fully_matched = false;
                let ty = test_place_ty(self, test_place);
                let not_contained = prior_candidates.iter().all(|(branch, _)| match branch {
                    TestBranch::Constant(value) => {
                        matches!(range_contains(range, value, &ty), Some(false))
                    }
                    _ => true,
                });
                not_contained.then_some(TestBranch::Failure)
            }
            (
                TestKind::If,
                TestableCase::Constant {
                    value,
                    kind: PatConstKind::Bool,
                },
            ) => {
                fully_matched = true;
                match value {
                    ConstValue::Bool(true) => Some(TestBranch::Success),
                    ConstValue::Bool(false) => Some(TestBranch::Failure),
                    other => unreachable!("a `bool` constant {other:?}"),
                }
            }
            (
                &TestKind::SliceLen {
                    len: test_len,
                    op: SliceLenOp::Equal,
                },
                &TestableCase::Slice {
                    len: pat_len,
                    op: pat_op,
                },
            ) => match (test_len.cmp(&pat_len), pat_op) {
                (Ordering::Equal, SliceLenOp::Equal) => {
                    fully_matched = true;
                    Some(TestBranch::Success)
                }
                (Ordering::Less, _) | (Ordering::Greater, SliceLenOp::Equal) => {
                    fully_matched = false;
                    Some(TestBranch::Failure)
                }
                (Ordering::Equal | Ordering::Greater, SliceLenOp::GreaterOrEqual) => {
                    fully_matched = false;
                    None
                }
            },
            (
                &TestKind::SliceLen {
                    len: test_len,
                    op: SliceLenOp::GreaterOrEqual,
                },
                &TestableCase::Slice {
                    len: pat_len,
                    op: pat_op,
                },
            ) => match (test_len.cmp(&pat_len), pat_op) {
                (Ordering::Equal, SliceLenOp::GreaterOrEqual) => {
                    fully_matched = true;
                    Some(TestBranch::Success)
                }
                (Ordering::Less, _) | (Ordering::Equal, SliceLenOp::Equal) => {
                    fully_matched = false;
                    Some(TestBranch::Success)
                }
                (Ordering::Greater, SliceLenOp::Equal) => {
                    fully_matched = false;
                    Some(TestBranch::Failure)
                }
                (Ordering::Greater, SliceLenOp::GreaterOrEqual) => {
                    fully_matched = false;
                    None
                }
            },
            (TestKind::Range(tested), TestableCase::Range(range)) => {
                if tested == range {
                    fully_matched = true;
                    Some(TestBranch::Success)
                } else {
                    // A range disjoint from the tested one matches only on
                    // failure.
                    fully_matched = false;
                    let ty = test_place_ty(self, test_place);
                    match ranges_overlap(tested, range, &ty) {
                        Some(false) => Some(TestBranch::Failure),
                        _ => None,
                    }
                }
            }
            (
                TestKind::Range(range),
                TestableCase::Constant {
                    value,
                    kind: PatConstKind::Bool | PatConstKind::IntOrChar | PatConstKind::Float,
                },
            ) => {
                fully_matched = false;
                let ty = test_place_ty(self, test_place);
                match range_contains(range, value, &ty) {
                    Some(false) => Some(TestBranch::Failure),
                    _ => None,
                }
            }
            (
                TestKind::StringEq { value: tested },
                TestableCase::Constant {
                    value,
                    kind: PatConstKind::String,
                },
            )
            | (
                TestKind::ScalarEq { value: tested },
                TestableCase::Constant {
                    value,
                    kind: PatConstKind::Float,
                },
            ) => {
                if tested == value {
                    fully_matched = true;
                    Some(TestBranch::Success)
                } else {
                    fully_matched = false;
                    Some(TestBranch::Failure)
                }
            }
            _ => {
                fully_matched = false;
                None
            }
        };
        if fully_matched {
            let pair = candidate.match_pairs.remove(pair_index);
            candidate.match_pairs.extend(pair.subpairs);
            candidate.sort_match_pairs();
        }
        branch
    }
}

fn test_place_ty(builder: &mut Builder<'_, '_>, place: &Place) -> TyKind {
    let ty = builder.place_ty(place);
    builder.cx.interner.kind(ty).clone()
}

/// A constant of a range's type, ordered as its type orders values.
#[derive(Clone, Copy, PartialEq, PartialOrd)]
enum Ordered {
    Int(i128),
    Uint(u128),
    Float(f64),
}

fn ordered(value: &ConstValue, ty: &TyKind) -> Ordered {
    match (value, ty) {
        (ConstValue::Int(bits), TyKind::Int(int)) => {
            let shift = 128 - int_bits(*int);
            Ordered::Int(((*bits << shift) as i128) >> shift)
        }
        (ConstValue::Int(bits), _) => Ordered::Uint(*bits),
        (ConstValue::Char(c), _) => Ordered::Uint(u128::from(u32::from(*c))),
        (ConstValue::Bool(b), _) => Ordered::Uint(u128::from(*b)),
        (ConstValue::Float(text), TyKind::Float(FloatTy::F32)) => {
            Ordered::Float(f64::from(text.parse::<f32>().expect("a checked literal")))
        }
        (ConstValue::Float(text), _) => {
            Ordered::Float(text.parse::<f64>().expect("a checked literal"))
        }
        (other, _) => unreachable!("an ordered constant {other:?}"),
    }
}

/// Whether `value` is in `range`; `None` when it cannot be told (a NaN).
fn range_contains(range: &PatRange, value: &ConstValue, ty: &TyKind) -> Option<bool> {
    let value = ordered(value, ty);
    let above_lo = match &range.lo {
        None => true,
        Some(lo) => ordered(lo, ty).partial_cmp(&value)?.is_le(),
    };
    // The second comparison only when needed, as rustc.
    if !above_lo {
        return Some(false);
    }
    Some(match &range.hi {
        None => true,
        Some(hi) => before_end(value.partial_cmp(&ordered(hi, ty))?, range.inclusive),
    })
}

/// Whether two ranges share a value; `None` when it cannot be told.
fn ranges_overlap(tested: &PatRange, other: &PatRange, ty: &TyKind) -> Option<bool> {
    let starts_before_end =
        |lo: &Option<ConstValue>, hi: &Option<ConstValue>, inclusive: bool| match (lo, hi) {
            (None, _) | (_, None) => Some(true),
            (Some(lo), Some(hi)) => Some(before_end(
                ordered(lo, ty).partial_cmp(&ordered(hi, ty))?,
                inclusive,
            )),
        };
    if !starts_before_end(&other.lo, &tested.hi, tested.inclusive)? {
        return Some(false);
    }
    starts_before_end(&tested.lo, &other.hi, other.inclusive)
}

/// Whether a value ordered so against a range's end is before it.
fn before_end(ordering: Ordering, inclusive: bool) -> bool {
    match ordering {
        Ordering::Less => true,
        Ordering::Equal => inclusive,
        Ordering::Greater => false,
    }
}
