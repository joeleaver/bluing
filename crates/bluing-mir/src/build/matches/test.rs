//! The tests match lowering performs on a place, and the code for them.

use crate::mir::Spanned;
use bluing_base::TextRange;
use bluing_hir::hir::AssocItem;
use bluing_hir::{FnId, Name};
use bluing_ty::layout::POINTER_BITS;
use bluing_ty::ty::{CallableId, GenericArg, Mutability, Region, Ty, TyKind};

use super::candidate::{
    MatchPairTree, PatConstKind, SliceLenOp, Test, TestBranch, TestKind, TestableCase,
};
use crate::build::Builder;
use crate::build::expr::len_of_slice_or_array;
use crate::mir::{
    BasicBlock, BinOp, BorrowKind, CallSource, Constant, ConstantValue, Operand, Place, Rvalue,
    SwitchTargets, TerminatorKind, UnwindAction, WithRetag,
};
use crate::thir::ConstValue;

impl Builder<'_, '_> {
    /// The test that decides `pair`'s pattern.
    pub(super) fn pick_test_for_match_pair(&self, pair: &MatchPairTree) -> Test {
        let kind = match &pair.testable_case {
            TestableCase::Variant { adt, .. } => TestKind::Switch { adt: *adt },
            TestableCase::Constant {
                kind: PatConstKind::Bool,
                ..
            } => TestKind::If,
            TestableCase::Constant {
                kind: PatConstKind::IntOrChar,
                ..
            } => TestKind::SwitchInt,
            TestableCase::Constant {
                value,
                kind: PatConstKind::String,
            } => TestKind::StringEq {
                value: value.clone(),
            },
            TestableCase::Constant {
                value,
                kind: PatConstKind::Float,
            } => TestKind::ScalarEq {
                value: value.clone(),
            },
            TestableCase::Range(range) => TestKind::Range(range.clone()),
            &TestableCase::Slice { len, op } => TestKind::SliceLen { len, op },
            TestableCase::Or { .. } => {
                unreachable!("or-patterns are expanded into subcandidates, not tested")
            }
        };
        Test {
            range: pair.pattern_range,
            kind,
        }
    }

    /// Tests `place` in `block`, going to the block of the outcome in
    /// `target_blocks`, or else to `otherwise_block`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn perform_test(
        &mut self,
        match_start_range: TextRange,
        scrutinee_range: TextRange,
        block: BasicBlock,
        otherwise_block: BasicBlock,
        place: Place,
        test: &Test,
        target_blocks: &[(TestBranch, BasicBlock)],
    ) {
        let target_block = |branch: TestBranch| {
            target_blocks
                .iter()
                .find(|(b, _)| *b == branch)
                .map_or(otherwise_block, |(_, block)| *block)
        };
        let range = test.range;
        let place_ty = self.place_ty(&place);
        match &test.kind {
            TestKind::Switch { adt } => {
                let otherwise = target_block(TestBranch::Failure);
                let mut values = Vec::new();
                let discriminants = self.cx.discriminants(self.consts, *adt);
                for (&variant, discriminant) in
                    self.cx.hir.enums[*adt].variants.iter().zip(discriminants)
                {
                    if let Some((_, block)) = target_blocks
                        .iter()
                        .find(|(b, _)| *b == TestBranch::Variant(variant))
                    {
                        values.push((truncate(discriminant as u128, POINTER_BITS), *block));
                    }
                }
                let isize = self
                    .cx
                    .interner
                    .intern(TyKind::Int(bluing_ty::ty::IntTy::Isize));
                let discr = self.temp(isize, range);
                self.cfg.push_assign(
                    block,
                    self.source_info(scrutinee_range),
                    discr.clone(),
                    Rvalue::Discriminant(place),
                );
                self.cfg.terminate(
                    block,
                    self.source_info(match_start_range),
                    TerminatorKind::SwitchInt {
                        discr: Operand::Move(discr),
                        targets: SwitchTargets { values, otherwise },
                    },
                );
            }
            TestKind::SwitchInt => {
                let otherwise = target_block(TestBranch::Failure);
                let values = target_blocks
                    .iter()
                    .filter_map(|(branch, block)| match branch {
                        TestBranch::Constant(value) => Some((switch_bits(value), *block)),
                        _ => None,
                    })
                    .collect();
                self.cfg.terminate(
                    block,
                    self.source_info(match_start_range),
                    TerminatorKind::SwitchInt {
                        discr: Operand::Copy(place),
                        targets: SwitchTargets { values, otherwise },
                    },
                );
            }
            TestKind::If => {
                let targets = SwitchTargets::if_(
                    target_block(TestBranch::Success),
                    target_block(TestBranch::Failure),
                );
                self.cfg.terminate(
                    block,
                    self.source_info(match_start_range),
                    TerminatorKind::SwitchInt {
                        discr: Operand::Copy(place),
                        targets,
                    },
                );
            }
            TestKind::StringEq { value } => {
                let (success, fail) = (
                    target_block(TestBranch::Success),
                    target_block(TestBranch::Failure),
                );
                // `<str as PartialEq>::eq(&place, "value")`.
                let ref_str =
                    self.cx
                        .interner
                        .intern(TyKind::Ref(Region::Erased, place_ty, Mutability::Not));
                let expected = Operand::Constant(Box::new(Constant {
                    ty: ref_str,
                    value: match value {
                        ConstValue::Str(s) => ConstantValue::Str(s.clone()),
                        other => unreachable!("a string constant {other:?}"),
                    },
                }));
                let actual = self.temp(ref_str, range);
                self.cfg.push_assign(
                    block,
                    self.source_info(range),
                    actual.clone(),
                    Rvalue::Ref(BorrowKind::Shared, place),
                );
                self.string_compare(block, success, fail, range, expected, Operand::Copy(actual));
            }
            TestKind::ScalarEq { value } => {
                let (success, fail) = (
                    target_block(TestBranch::Success),
                    target_block(TestBranch::Failure),
                );
                let expected = self.const_operand(value, place_ty);
                self.compare(
                    block,
                    success,
                    fail,
                    range,
                    BinOp::Eq,
                    expected,
                    Operand::Copy(place),
                );
            }
            TestKind::Range(pat_range) => {
                let (success, fail) = (
                    target_block(TestBranch::Success),
                    target_block(TestBranch::Failure),
                );
                // `lo <= value && value <= hi` (or `< hi`).
                let value = Operand::Copy(place);
                let intermediate = if pat_range.lo.is_none() {
                    block
                } else if pat_range.hi.is_none() {
                    success
                } else {
                    self.cfg.start_new_block()
                };
                if let Some(lo) = &pat_range.lo {
                    let lo = self.const_operand(lo, pat_range.ty);
                    self.compare(
                        block,
                        intermediate,
                        fail,
                        range,
                        BinOp::Le,
                        lo,
                        value.clone(),
                    );
                }
                if let Some(hi) = &pat_range.hi {
                    let hi = self.const_operand(hi, pat_range.ty);
                    let op = if pat_range.inclusive {
                        BinOp::Le
                    } else {
                        BinOp::Lt
                    };
                    self.compare(intermediate, success, fail, range, op, value, hi);
                }
            }
            &TestKind::SliceLen { len, op } => {
                let usize_ty = self.cx.interner.usize();
                let actual = self.temp(usize_ty, range);
                let length = len_of_slice_or_array(self, block, place, range);
                self.cfg.push_assign(
                    block,
                    self.source_info(range),
                    actual.clone(),
                    Rvalue::Use(length, WithRetag::Yes),
                );
                let expected = self.temp(usize_ty, range);
                self.cfg.push_assign_constant(
                    block,
                    self.source_info(range),
                    expected.clone(),
                    Constant {
                        ty: usize_ty,
                        value: ConstantValue::Scalar(u128::from(len)),
                    },
                );
                let (success, fail) = (
                    target_block(TestBranch::Success),
                    target_block(TestBranch::Failure),
                );
                let op = match op {
                    SliceLenOp::Equal => BinOp::Eq,
                    SliceLenOp::GreaterOrEqual => BinOp::Ge,
                };
                self.compare(
                    block,
                    success,
                    fail,
                    range,
                    op,
                    Operand::Move(actual),
                    Operand::Move(expected),
                );
            }
        }
    }

    /// Branches on `left op right`.
    #[allow(clippy::too_many_arguments)]
    fn compare(
        &mut self,
        block: BasicBlock,
        success: BasicBlock,
        fail: BasicBlock,
        range: TextRange,
        op: BinOp,
        left: Operand,
        right: Operand,
    ) {
        let bool_ty = self.cx.interner.bool();
        let result = self.temp(bool_ty, range);
        self.cfg.push_assign(
            block,
            self.source_info(range),
            result.clone(),
            Rvalue::BinaryOp(op, Box::new((left, right))),
        );
        self.cfg.terminate(
            block,
            self.source_info(range),
            TerminatorKind::SwitchInt {
                discr: Operand::Move(result),
                targets: SwitchTargets::if_(success, fail),
            },
        );
    }

    /// Branches on `<str as PartialEq>::eq(value, expected)`.
    fn string_compare(
        &mut self,
        block: BasicBlock,
        success: BasicBlock,
        fail: BasicBlock,
        range: TextRange,
        expected: Operand,
        value: Operand,
    ) {
        let str_ty = self.cx.interner.intern(TyKind::Str);
        let eq = self.lang_method("eq", "eq");
        let substs = self
            .cx
            .interner
            .substs(vec![GenericArg::Ty(str_ty), GenericArg::Ty(str_ty)]);
        let func_ty = self
            .cx
            .interner
            .intern(TyKind::FnDef(CallableId::Fn(eq), substs));
        let bool_ty = self.cx.interner.bool();
        let result = self.temp(bool_ty, range);
        let eq_block = self.cfg.start_new_block();
        self.cfg.terminate(
            block,
            self.source_info(range),
            TerminatorKind::Call {
                func: Operand::Constant(Box::new(Constant {
                    ty: func_ty,
                    value: ConstantValue::ZeroSized,
                })),
                // rustc's are dummy spans.
                args: vec![
                    Spanned {
                        node: value,
                        range: TextRange::default(),
                    },
                    Spanned {
                        node: expected,
                        range: TextRange::default(),
                    },
                ],
                destination: result.clone(),
                target: Some(eq_block),
                unwind: UnwindAction::Continue,
                source: CallSource::MatchCmp,
            },
        );
        self.diverge_from(block);
        self.cfg.terminate(
            eq_block,
            self.source_info(range),
            TerminatorKind::SwitchInt {
                discr: Operand::Move(result),
                targets: SwitchTargets::if_(success, fail),
            },
        );
    }

    /// A pattern constant as an operand of type `ty`.
    pub(super) fn const_operand(&self, value: &ConstValue, ty: Ty) -> Operand {
        let bits = match value {
            &ConstValue::Float(bits) => bits,
            value => switch_bits(value),
        };
        Operand::Constant(Box::new(Constant {
            ty,
            value: ConstantValue::Scalar(bits),
        }))
    }

    /// The method `name` of the lang item trait `lang`.
    pub(in crate::build) fn lang_method(&self, lang: &str, name: &str) -> FnId {
        let trait_id = self
            .cx
            .lang_trait(lang)
            .unwrap_or_else(|| panic!("the standard library defines `{lang}`"));
        let name = Name::new(name);
        self.cx.hir.traits[trait_id]
            .items
            .iter()
            .find_map(|&item| match item {
                AssocItem::Fn(id) if self.cx.hir.functions[id].name == name => Some(id),
                _ => None,
            })
            .unwrap_or_else(|| panic!("`{lang}` has a method `{name}`"))
    }
}

/// The bits of a `bool`, `char` or integer constant.
fn switch_bits(value: &ConstValue) -> u128 {
    match value {
        ConstValue::Bool(b) => u128::from(*b),
        ConstValue::Char(c) => u128::from(u32::from(*c)),
        ConstValue::Int(bits) => *bits,
        other => unreachable!("a switch on {other:?}"),
    }
}

fn truncate(value: u128, bits: u32) -> u128 {
    if bits == 128 {
        value
    } else {
        value & ((1 << bits) - 1)
    }
}
