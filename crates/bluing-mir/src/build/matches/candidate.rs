//! The data `match` lowering works on: candidates (an arm's pattern, or an
//! alternative of an or-pattern in it), the tests their patterns still
//! need (match pairs), and what is left of them once matched.

use std::rc::Rc;

use bluing_base::TextRange;
use bluing_hir::body::LocalId;
use bluing_hir::{EnumId, VariantId};
use bluing_ty::ty::Ty;

use crate::mir::{BasicBlock, Local, Place};
use crate::thir::{BindingMode, ConstValue};

/// A pattern taken apart into its tests and bindings.
#[derive(Clone, Debug)]
pub(super) struct FlatPat {
    pub(super) match_pairs: Vec<MatchPairTree>,
    pub(super) extra_data: PatternExtraData,
}

/// What a matched pattern binds.
#[derive(Clone, Debug)]
pub(super) struct PatternExtraData {
    pub(super) range: TextRange,
    pub(super) bindings: Vec<SubpatternBindings>,
}

#[derive(Clone, Debug)]
pub(super) enum SubpatternBindings {
    One(Binding),
    /// The bindings of an or-pattern here, which its subcandidates hold.
    FromOrPattern,
}

/// A binding of a matched place to a variable.
#[derive(Clone, Debug)]
pub(super) struct Binding {
    pub(super) range: TextRange,
    pub(super) source: Place,
    pub(super) var: LocalId,
    pub(super) mode: BindingMode,
}

/// A test a place needs for a pattern to match, and the tests of its
/// subpatterns, which only make sense once it passes.
#[derive(Clone, Debug)]
pub(super) struct MatchPairTree {
    pub(super) place: Place,
    pub(super) testable_case: TestableCase,
    pub(super) subpairs: Vec<MatchPairTree>,
    pub(super) pattern_range: TextRange,
}

#[derive(Clone, Debug)]
pub(super) enum TestableCase {
    Variant {
        adt: EnumId,
        variant: VariantId,
    },
    Constant {
        value: ConstValue,
        kind: PatConstKind,
    },
    Range(Rc<PatRange>),
    Slice {
        len: u64,
        op: SliceLenOp,
    },
    Or {
        pats: Vec<FlatPat>,
    },
}

impl TestableCase {
    pub(super) fn as_range(&self) -> Option<&PatRange> {
        match self {
            TestableCase::Range(range) => Some(range),
            _ => None,
        }
    }
}

/// How a constant in a pattern is tested.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum PatConstKind {
    Bool,
    IntOrChar,
    Float,
    String,
}

/// A range pattern of type `ty`; a missing end is unbounded.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct PatRange {
    pub(super) lo: Option<ConstValue>,
    pub(super) hi: Option<ConstValue>,
    pub(super) inclusive: bool,
    pub(super) ty: Ty,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SliceLenOp {
    Equal,
    GreaterOrEqual,
}

/// A test performed on a place.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum TestKind {
    /// A switch on an enum's discriminant.
    Switch {
        adt: EnumId,
    },
    /// A switch on an integer or `char`'s value.
    SwitchInt,
    /// A `bool`.
    If,
    /// Comparing a `str` with a constant, with `PartialEq`.
    StringEq {
        value: ConstValue,
    },
    /// Comparing a float with a constant.
    ScalarEq {
        value: ConstValue,
    },
    Range(Rc<PatRange>),
    SliceLen {
        len: u64,
        op: SliceLenOp,
    },
}

#[derive(Clone, Debug)]
pub(super) struct Test {
    pub(super) range: TextRange,
    pub(super) kind: TestKind,
}

/// An outcome of a test.
#[derive(Clone, Debug, PartialEq)]
pub(super) enum TestBranch {
    Success,
    Constant(ConstValue),
    Variant(VariantId),
    Failure,
}

/// A pattern (or an alternative of an or-pattern in one) being matched,
/// and the blocks lowering found for it.
#[derive(Debug)]
pub(super) struct Candidate {
    /// The tests still to pass; or-patterns last.
    pub(super) match_pairs: Vec<MatchPairTree>,
    /// The alternatives of an or-pattern expanded from this candidate.
    pub(super) subcandidates: Vec<Candidate>,
    pub(super) has_guard: bool,
    pub(super) extra_data: PatternExtraData,
    /// The or-pattern the subcandidates came from.
    pub(super) or_range: Option<TextRange>,
    /// Where the pattern has matched, before its bindings.
    pub(super) pre_binding_block: Option<BasicBlock>,
    /// Where to go when the guard (or for a subcandidate, a later test)
    /// fails.
    pub(super) otherwise_block: Option<BasicBlock>,
    /// Where testing this candidate starts, for the false edges from the
    /// candidate before it.
    pub(super) false_edge_start_block: Option<BasicBlock>,
}

impl Candidate {
    pub(super) fn from_flat_pat(flat_pat: FlatPat, has_guard: bool) -> Candidate {
        let mut candidate = Candidate {
            match_pairs: flat_pat.match_pairs,
            extra_data: flat_pat.extra_data,
            has_guard,
            subcandidates: Vec::new(),
            or_range: None,
            otherwise_block: None,
            pre_binding_block: None,
            false_edge_start_block: None,
        };
        candidate.sort_match_pairs();
        candidate
    }

    /// Moves or-patterns to the end: other tests may decide them.
    pub(super) fn sort_match_pairs(&mut self) {
        self.match_pairs
            .sort_by_key(|pair| matches!(pair.testable_case, TestableCase::Or { .. }));
    }

    pub(super) fn starts_with_or_pattern(&self) -> bool {
        matches!(
            self.match_pairs.first(),
            Some(MatchPairTree {
                testable_case: TestableCase::Or { .. },
                ..
            })
        )
    }

    /// Visits the leaves (candidates without subcandidates), first to last.
    pub(super) fn visit_leaves(&mut self, visit: &mut impl FnMut(&mut Candidate)) {
        if self.subcandidates.is_empty() {
            visit(self);
        } else {
            for sub in &mut self.subcandidates {
                sub.visit_leaves(visit);
            }
        }
    }

    /// Visits the leaves, last to first.
    pub(super) fn visit_leaves_rev(&mut self, visit: &mut impl FnMut(&mut Candidate)) {
        if self.subcandidates.is_empty() {
            visit(self);
        } else {
            for sub in self.subcandidates.iter_mut().rev() {
                sub.visit_leaves_rev(visit);
            }
        }
    }
}

/// A leaf of a matched candidate: where it matched and where to go if its
/// guard fails, with all its bindings.
#[derive(Clone, Debug)]
pub(super) struct MatchTreeSubBranch {
    pub(super) success_block: BasicBlock,
    pub(super) otherwise_block: BasicBlock,
    pub(super) bindings: Vec<Binding>,
}

/// The leaves of one arm's candidate.
#[derive(Clone, Debug)]
pub(super) struct MatchTreeBranch {
    pub(super) sub_branches: Vec<MatchTreeSubBranch>,
}

/// The decision tree of a `match`: a branch per arm, the block reached
/// when no arm matches, and the fake borrows its guards need.
#[derive(Debug)]
pub(super) struct BuiltMatchTree {
    pub(super) branches: Vec<MatchTreeBranch>,
    pub(super) otherwise_block: BasicBlock,
    pub(super) fake_borrow_temps: Vec<(Place, Local, crate::mir::FakeBorrowKind)>,
}

impl MatchTreeBranch {
    pub(super) fn from_candidate(candidate: Candidate) -> MatchTreeBranch {
        let mut sub_branches = Vec::new();
        let mut parents = Vec::new();
        collect_sub_branches(candidate, &mut parents, &mut sub_branches);
        MatchTreeBranch { sub_branches }
    }
}

fn collect_sub_branches(
    candidate: Candidate,
    parents: &mut Vec<PatternExtraData>,
    out: &mut Vec<MatchTreeSubBranch>,
) {
    if candidate.subcandidates.is_empty() {
        debug_assert!(candidate.match_pairs.is_empty());
        out.push(MatchTreeSubBranch {
            success_block: candidate
                .pre_binding_block
                .expect("a matched leaf has a block"),
            otherwise_block: candidate
                .otherwise_block
                .expect("a matched leaf has a block"),
            bindings: sub_branch_bindings(parents, &candidate.extra_data.bindings),
        });
        return;
    }
    parents.push(candidate.extra_data);
    for sub in candidate.subcandidates {
        collect_sub_branches(sub, parents, out);
    }
    parents.pop();
}

/// The bindings of a leaf, with those of its parent candidates, in the
/// order the pattern binds them: an or-pattern's in its place among the
/// others.
fn sub_branch_bindings(
    parents: &[PatternExtraData],
    leaf_bindings: &[SubpatternBindings],
) -> Vec<Binding> {
    let mut all = Vec::new();
    let mut remainder = parents
        .iter()
        .map(|parent| parent.bindings.as_slice())
        .chain([leaf_bindings])
        // Or-patterns without bindings were never expanded into these.
        .filter(|bindings| !bindings.is_empty());
    if let Some(bindings) = remainder.next() {
        push_sub_branch_bindings(&mut all, bindings, &mut remainder);
    }
    debug_assert!(
        remainder.next().is_none(),
        "every alternative of an or-pattern binds the same variables"
    );
    all
}

fn push_sub_branch_bindings<'c>(
    flattened: &mut Vec<Binding>,
    bindings: &'c [SubpatternBindings],
    remainder: &mut impl Iterator<Item = &'c [SubpatternBindings]>,
) {
    for binding in bindings {
        match binding {
            SubpatternBindings::One(binding) => flattened.push(binding.clone()),
            SubpatternBindings::FromOrPattern => {
                let sub = remainder
                    .next()
                    .expect("an or-pattern with bindings has a subcandidate");
                push_sub_branch_bindings(flattened, sub, remainder);
            }
        }
    }
}
