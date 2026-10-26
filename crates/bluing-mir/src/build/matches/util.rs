//! False edges, and the fake borrows that keep a `match`'s guards from
//! changing what it tests.

use bluing_base::TextRange;
use bluing_ty::ty::{Mutability, Region, TyKind};

use super::candidate::{Candidate, FlatPat, MatchPairTree, SubpatternBindings, TestableCase};
use crate::build::Builder;
use crate::mir::{
    BasicBlock, BorrowKind, FakeBorrowKind, Local, LocalDecl, LocalInfo, MutBorrowKind, Place,
    PlaceElem, SourceInfo, TerminatorKind,
};

impl Builder<'_, '_> {
    /// Goes from `from` to `real_target`, with a false edge to
    /// `imaginary_target` for borrow checking.
    pub(super) fn false_edges(
        &mut self,
        from: BasicBlock,
        real_target: BasicBlock,
        imaginary_target: BasicBlock,
        range: TextRange,
    ) {
        if imaginary_target != real_target {
            self.cfg.terminate(
                from,
                self.source_info(range),
                TerminatorKind::FalseEdge {
                    real_target,
                    imaginary_target,
                },
            );
        } else {
            self.cfg.goto(from, self.source_info(range), real_target);
        }
    }
}

/// The places a `match` with guards tests or binds through references, to
/// fake-borrow while the guards run, each with the temporary holding its
/// borrow.
pub(super) fn collect_fake_borrows(
    builder: &mut Builder<'_, '_>,
    candidates: &[Candidate],
    range: TextRange,
) -> Vec<(Place, Local, FakeBorrowKind)> {
    if candidates.iter().all(|candidate| !candidate.has_guard) {
        return Vec::new();
    }
    let mut collector = FakeBorrowCollector {
        fake_borrows: Vec::new(),
    };
    for candidate in candidates {
        collector.visit_candidate(candidate);
    }
    collector
        .fake_borrows
        .into_iter()
        .map(|(place, kind)| {
            let place_ty = builder.place_ty(&place);
            let ty =
                builder
                    .cx
                    .interner
                    .intern(TyKind::Ref(Region::Erased, place_ty, Mutability::Not));
            let temp = builder.push_local(LocalDecl {
                mutability: Mutability::Mut,
                ty,
                source_info: SourceInfo::outermost(range),
                info: LocalInfo::FakeBorrow,
            });
            (place, temp, kind)
        })
        .collect()
}

struct FakeBorrowCollector {
    /// In the order found, without duplicates.
    fake_borrows: Vec<(Place, FakeBorrowKind)>,
}

impl FakeBorrowCollector {
    fn get(&self, place: &Place) -> Option<FakeBorrowKind> {
        self.fake_borrows
            .iter()
            .find(|(p, _)| p == place)
            .map(|(_, kind)| *kind)
    }

    fn insert(&mut self, place: Place, kind: FakeBorrowKind) {
        match self.fake_borrows.iter_mut().find(|(p, _)| *p == place) {
            Some(entry) => entry.1 = kind,
            None => self.fake_borrows.push((place, kind)),
        }
    }

    /// Fake-borrows `place` and the places behind references it is in.
    fn fake_borrow(&mut self, place: Place, kind: FakeBorrowKind) {
        if self.get(&place).is_some_and(|existing| existing >= kind) {
            return;
        }
        self.insert(place.clone(), kind);
        self.fake_borrow_deref_prefixes(&place, kind);
    }

    /// Fake-borrows the prefixes of `place` that are dereferences: for
    /// other projections, a borrow of the place conflicts with changing
    /// its base already.
    fn fake_borrow_deref_prefixes(&mut self, place: &Place, kind: FakeBorrowKind) {
        for (prefix, elem) in place.iter_projections().rev() {
            if *elem == PlaceElem::Deref {
                if self.get(&prefix).is_some_and(|existing| existing >= kind) {
                    return;
                }
                self.insert(prefix, kind);
            }
        }
    }

    fn visit_candidate(&mut self, candidate: &Candidate) {
        for binding in &candidate.extra_data.bindings {
            if let SubpatternBindings::One(binding) = binding {
                self.fake_borrow_deref_prefixes(&binding.source, FakeBorrowKind::Shallow);
            }
        }
        for pair in &candidate.match_pairs {
            self.visit_match_pair(pair);
        }
    }

    fn visit_flat_pat(&mut self, flat_pat: &FlatPat) {
        for binding in &flat_pat.extra_data.bindings {
            if let SubpatternBindings::One(binding) = binding {
                self.fake_borrow_deref_prefixes(&binding.source, FakeBorrowKind::Shallow);
            }
        }
        for pair in &flat_pat.match_pairs {
            self.visit_match_pair(pair);
        }
    }

    fn visit_match_pair(&mut self, pair: &MatchPairTree) {
        if let TestableCase::Or { pats } = &pair.testable_case {
            for flat_pat in pats {
                self.visit_flat_pat(flat_pat);
            }
        } else {
            // The place switched on may not change.
            self.fake_borrow(pair.place.clone(), FakeBorrowKind::Shallow);
            for subpair in &pair.subpairs {
                self.visit_match_pair(subpair);
            }
        }
    }
}

/// The borrow a `ref` binding (or a reference pattern's) makes.
pub(super) fn ref_pat_borrow_kind(mutability: Mutability) -> BorrowKind {
    match mutability {
        Mutability::Mut => BorrowKind::Mut {
            kind: MutBorrowKind::Default,
        },
        Mutability::Not => BorrowKind::Shared,
    }
}
