//! Lowering patterns to a decision tree, as rustc does: test the first
//! candidate's first match pair, sort the candidates by the test's
//! outcome, and go on with each outcome's candidates; expand or-patterns
//! into subcandidates when they come first.

use std::mem;

use bluing_base::TextRange;

use super::candidate::{
    BuiltMatchTree, Candidate, FlatPat, MatchPairTree, MatchTreeBranch, TestableCase,
};
use super::util::collect_fake_borrows;
use crate::build::{BlockAnd, BlockAndExt, Builder, unpack};
use crate::mir::{BasicBlock, FakeReadCause, Place, TerminatorKind};
use crate::thir::Pat;

impl Builder<'_, '_> {
    /// Builds the tests of `patterns` (each with whether its arm has a
    /// guard) on `scrutinee` from `block`. With false edges from each
    /// candidate to the next, borrow checking sees the arms as tried in
    /// order. An irrefutable match's `otherwise` block is unreachable.
    pub(super) fn lower_match_tree(
        &mut self,
        block: BasicBlock,
        scrutinee_range: TextRange,
        scrutinee: &Place,
        match_start_range: TextRange,
        patterns: Vec<(&Pat, bool)>,
        refutable: bool,
    ) -> BuiltMatchTree {
        let mut candidates: Vec<Candidate> = patterns
            .into_iter()
            .map(|(pat, has_guard)| {
                let flat_pat = FlatPat::new(scrutinee.clone(), pat, self);
                Candidate::from_flat_pat(flat_pat, has_guard)
            })
            .collect();
        let fake_borrow_temps = collect_fake_borrows(self, &candidates, scrutinee_range);
        let mut refs: Vec<&mut Candidate> = candidates.iter_mut().collect();
        let otherwise_block =
            self.match_candidates(match_start_range, scrutinee_range, block, &mut refs);
        let mut next_candidate_start_block = refutable.then_some(otherwise_block);
        for candidate in candidates.iter_mut().rev() {
            let has_guard = candidate.has_guard;
            candidate.visit_leaves_rev(&mut |leaf| {
                if let Some(next_start) = next_candidate_start_block {
                    let range = leaf.extra_data.range;
                    // Falsely branch to the next candidate before the
                    // bindings, and when the guard fails.
                    let old_pre_binding = leaf.pre_binding_block.expect("a leaf matched");
                    let new_pre_binding = self.cfg.start_new_block();
                    self.false_edges(old_pre_binding, new_pre_binding, next_start, range);
                    leaf.pre_binding_block = Some(new_pre_binding);
                    if has_guard {
                        let new_otherwise = self.cfg.start_new_block();
                        let old_otherwise = leaf.otherwise_block.expect("a leaf matched");
                        self.false_edges(new_otherwise, old_otherwise, next_start, range);
                        leaf.otherwise_block = Some(new_otherwise);
                    }
                }
                assert!(leaf.false_edge_start_block.is_some());
                next_candidate_start_block = leaf.false_edge_start_block;
            });
        }
        if !refutable {
            // A match on a place of a type without values reads nothing;
            // the read makes the place have to be initialized.
            self.cfg.push_fake_read(
                otherwise_block,
                self.source_info(scrutinee_range),
                FakeReadCause::ForMatchedPlace,
                scrutinee.clone(),
            );
            self.cfg.terminate(
                otherwise_block,
                self.source_info(scrutinee_range),
                TerminatorKind::Unreachable,
            );
        }
        BuiltMatchTree {
            branches: candidates
                .into_iter()
                .map(MatchTreeBranch::from_candidate)
                .collect(),
            otherwise_block,
            fake_borrow_temps,
        }
    }

    /// Builds the tests of `candidates` from `start_block`; returns the
    /// block reached when none matches.
    fn match_candidates(
        &mut self,
        range: TextRange,
        scrutinee_range: TextRange,
        mut start_block: BasicBlock,
        candidates: &mut [&mut Candidate],
    ) -> BasicBlock {
        if let [first, ..] = candidates
            && first.false_edge_start_block.is_none()
        {
            first.false_edge_start_block = Some(start_block);
        }
        let rest = match candidates {
            [] => return start_block,
            [first, remaining @ ..] if first.match_pairs.is_empty() => {
                // The first candidate matched: the rest are tried when its
                // guard fails.
                let remainder_start = self.select_matched_candidate(first, start_block);
                remainder_start.and(remaining)
            }
            candidates if candidates.iter().any(|c| c.starts_with_or_pattern()) => {
                self.expand_and_match_or_candidates(range, scrutinee_range, start_block, candidates)
            }
            candidates => self.test_candidates(range, scrutinee_range, candidates, start_block),
        };
        let remaining = unpack!(start_block = rest);
        self.match_candidates(range, scrutinee_range, start_block, remaining)
    }

    fn select_matched_candidate(
        &mut self,
        candidate: &mut Candidate,
        start: BasicBlock,
    ) -> BasicBlock {
        assert!(candidate.otherwise_block.is_none());
        assert!(candidate.pre_binding_block.is_none());
        assert!(candidate.subcandidates.is_empty());
        candidate.pre_binding_block = Some(start);
        // Where the next candidate starts.
        let otherwise = self.cfg.start_new_block();
        candidate.otherwise_block = Some(otherwise);
        otherwise
    }

    /// Expands the leading or-patterns of the candidates up to one that has
    /// more to test after its or-pattern (whose `otherwise` cases could not
    /// be told apart otherwise), and builds their tests.
    fn expand_and_match_or_candidates<'b, 'c>(
        &mut self,
        range: TextRange,
        scrutinee_range: TextRange,
        start_block: BasicBlock,
        candidates: &'b mut [&'c mut Candidate],
    ) -> BlockAnd<&'b mut [&'c mut Candidate]> {
        let expand_until = candidates
            .iter()
            .position(|c| c.match_pairs.len() > 1 && c.starts_with_or_pattern())
            .map_or(candidates.len(), |position| position + 1);
        let (to_expand, remaining) = candidates.split_at_mut(expand_until);
        let mut expanded: Vec<&mut Candidate> = Vec::new();
        for candidate in to_expand.iter_mut() {
            if candidate.starts_with_or_pattern() {
                let or_pair = candidate.match_pairs.remove(0);
                self.create_or_subcandidates(candidate, or_pair);
                expanded.extend(candidate.subcandidates.iter_mut());
            } else {
                expanded.push(candidate);
            }
        }
        let remainder_start =
            self.match_candidates(range, scrutinee_range, start_block, &mut expanded);
        for candidate in to_expand.iter_mut() {
            if !candidate.subcandidates.is_empty() {
                self.merge_trivial_subcandidates(candidate);
            }
        }
        if let Some(last) = to_expand.last_mut() {
            self.test_remaining_match_pairs_after_or(range, scrutinee_range, last);
        }
        remainder_start.and(remaining)
    }

    fn create_or_subcandidates(&mut self, candidate: &mut Candidate, pair: MatchPairTree) {
        let TestableCase::Or { pats } = pair.testable_case else {
            unreachable!("an or-pattern is expanded")
        };
        candidate.or_range = Some(pair.pattern_range);
        candidate.subcandidates = pats
            .into_iter()
            .map(|flat_pat| Candidate::from_flat_pat(flat_pat, candidate.has_guard))
            .collect();
        candidate.subcandidates[0].false_edge_start_block = candidate.false_edge_start_block;
    }

    /// Joins the alternatives of an or-pattern that bind nothing and have
    /// nothing more to test into one leaf.
    fn merge_trivial_subcandidates(&mut self, candidate: &mut Candidate) {
        if candidate.has_guard {
            return;
        }
        let can_merge = candidate
            .subcandidates
            .iter()
            .all(|sub| sub.subcandidates.is_empty() && sub.extra_data.bindings.is_empty());
        if !can_merge {
            return;
        }
        let shared_pre_binding = self.cfg.start_new_block();
        let or_range = candidate
            .or_range
            .take()
            .expect("expanded from an or-pattern");
        if candidate.false_edge_start_block.is_none() {
            candidate.false_edge_start_block = candidate.subcandidates[0].false_edge_start_block;
        }
        let mut last_otherwise = None;
        for sub in mem::take(&mut candidate.subcandidates) {
            let block = sub.pre_binding_block.expect("the subcandidate matched");
            self.cfg
                .goto(block, self.source_info(or_range), shared_pre_binding);
            last_otherwise = sub.otherwise_block;
        }
        candidate.pre_binding_block = Some(shared_pre_binding);
        assert!(last_otherwise.is_some());
        candidate.otherwise_block = last_otherwise;
    }

    /// Tests the or-patterns left after a candidate's first one in each of
    /// its leaves.
    fn test_remaining_match_pairs_after_or(
        &mut self,
        range: TextRange,
        scrutinee_range: TextRange,
        candidate: &mut Candidate,
    ) {
        if candidate.match_pairs.is_empty() {
            return;
        }
        let or_range = candidate.or_range.unwrap_or(candidate.extra_data.range);
        let mut last_otherwise = None;
        candidate.visit_leaves(&mut |leaf| last_otherwise = leaf.otherwise_block);
        let remaining = mem::take(&mut candidate.match_pairs);
        debug_assert!(
            remaining
                .iter()
                .all(|pair| matches!(pair.testable_case, TestableCase::Or { .. }))
        );
        candidate.visit_leaves(&mut |leaf| {
            assert!(leaf.match_pairs.is_empty());
            leaf.match_pairs.extend(remaining.iter().cloned());
            let or_start = leaf.pre_binding_block.expect("the leaf matched");
            let otherwise =
                self.match_candidates(range, scrutinee_range, or_start, &mut [&mut *leaf]);
            // In `(P | Q, R | S)`, when `P` matches and `R | S` does not,
            // `Q` cannot match either: skip it, unless a guard failing can
            // get there too.
            let or_otherwise = if leaf.has_guard {
                leaf.otherwise_block.expect("the leaf matched")
            } else {
                last_otherwise.expect("a leaf matched")
            };
            self.cfg
                .goto(otherwise, self.source_info(or_range), or_otherwise);
        });
    }

    /// Tests the first candidate's first match pair, and goes on with the
    /// candidates for each outcome; returns where the candidates the test
    /// did not concern start.
    fn test_candidates<'b, 'c>(
        &mut self,
        range: TextRange,
        scrutinee_range: TextRange,
        candidates: &'b mut [&'c mut Candidate],
        start_block: BasicBlock,
    ) -> BlockAnd<&'b mut [&'c mut Candidate]> {
        let pair = &candidates[0].match_pairs[0];
        let test = self.pick_test_for_match_pair(pair);
        let match_place = pair.place.clone();
        let partitioned = self.partition_candidates_into_buckets(&match_place, &test, candidates);
        let remainder_start = self.cfg.start_new_block();
        let mut target_blocks = Vec::new();
        for (branch, mut candidates) in partitioned.target_candidates {
            let branch_start = self.cfg.start_new_block();
            let branch_otherwise =
                self.match_candidates(range, scrutinee_range, branch_start, &mut candidates);
            self.cfg
                .goto(branch_otherwise, self.source_info(range), remainder_start);
            target_blocks.push((branch, branch_start));
        }
        self.perform_test(
            range,
            scrutinee_range,
            start_block,
            remainder_start,
            match_place,
            &test,
            &target_blocks,
        );
        remainder_start.and(partitioned.remaining_candidates)
    }
}
