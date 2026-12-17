//! Enum discriminants, as rustc's `AdtDef` computes them when asked: a
//! variant's written discriminant is an anonymous constant of the enum's
//! discriminant type (`isize`: Bluing supports no `repr(inttype)`),
//! evaluated when needed; any other is the previous variant's plus one,
//! wrapping, or 0 for the first. Discriminants are `isize` values,
//! sign-extended to `i128`.

use bluing_hir::ra_ap_syntax::AstNode;
use bluing_hir::{AnonConstId, EnumId, VariantId};

use crate::layout::POINTER_BITS;
use crate::layout::abi::sign_extend;
use crate::ty::{Const, IntTy, Ty, TyKind};
use crate::{ConstEval, TyCx};

/// Where a variant's discriminant comes from (rustc's `VariantDiscr`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VariantDiscr {
    /// Written: the value of this anonymous constant.
    Explicit(AnonConstId),
    /// The discriminant of the variant this many before it, plus as many;
    /// `Relative(i)` of the `i`th variant, when none before it is written,
    /// counts from 0.
    Relative(u32),
}

/// The size of a discriminant, in bytes.
const DISCR_SIZE: u64 = POINTER_BITS as u64 / 8;

impl TyCx<'_> {
    /// Lowers the written discriminants of enum `id`, as anonymous
    /// constants of type `isize` (rustc's `type_of` for them), and records
    /// where each variant's discriminant comes from.
    pub(crate) fn collect_discriminants(&mut self, id: EnumId) {
        let hir = self.hir;
        let isize = self.discr_ty();
        let mut distance = 0;
        for &variant in &hir.enums[id].variants {
            let discr = match &hir.variants[variant].discriminant {
                Some(expr) => {
                    distance = 0;
                    let root = self.files.get(expr.file).tree.syntax().clone();
                    let range = expr.value.to_node(&root).syntax().text_range();
                    self.lower_anon_const(expr.file, range, isize);
                    let anon = self.anon_consts.find(expr.file, range);
                    VariantDiscr::Explicit(anon.expect("resolving found every discriminant"))
                }
                None => VariantDiscr::Relative(distance),
            };
            distance += 1;
            self.items.variant_discrs.insert(variant, discr);
        }
    }

    /// The type of every enum's discriminants (rustc's `discr_type`).
    pub fn discr_ty(&mut self) -> Ty {
        self.interner.intern(TyKind::Int(IntTy::Isize))
    }

    /// Where `variant`'s discriminant comes from.
    pub fn variant_discr(&self, variant: VariantId) -> VariantDiscr {
        self.items.variant_discrs[variant]
    }

    /// The value of written discriminant `id`, or `None` if evaluating it
    /// failed, which was reported (rustc's `eval_explicit_discr`).
    pub fn eval_explicit_discr(
        &mut self,
        consts: &mut dyn ConstEval,
        id: AnonConstId,
    ) -> Option<i128> {
        match self.anon_const_value(consts, id) {
            Const::Value(bits) => Some(sign_extend(bits, DISCR_SIZE)),
            // A discriminant may not use generic parameters, so one that
            // depends on them had an error.
            _ => None,
        }
    }

    /// The discriminant of each variant of enum `id`, in order (rustc's
    /// `AdtDef::discriminants`). One whose evaluation failed is the
    /// previous one's plus one.
    pub fn discriminants(&mut self, consts: &mut dyn ConstEval, id: EnumId) -> Vec<i128> {
        let mut prev: Option<i128> = None;
        let mut discriminants = Vec::new();
        for &variant in &self.hir.enums[id].variants {
            let mut discr = prev.map_or(0, wrap_incr);
            if let VariantDiscr::Explicit(anon) = self.variant_discr(variant)
                && let Some(value) = self.eval_explicit_discr(consts, anon)
            {
                discr = value;
            }
            prev = Some(discr);
            discriminants.push(discr);
        }
        discriminants
    }

    /// The discriminant of `variant`, evaluating at most the written one
    /// it counts from (rustc's `discriminant_for_variant`).
    pub fn discriminant_for_variant(
        &mut self,
        consts: &mut dyn ConstEval,
        variant: VariantId,
    ) -> i128 {
        let (explicit, offset) = self.discriminant_def_for_variant(variant);
        let base = explicit
            .and_then(|anon| self.eval_explicit_discr(consts, anon))
            .unwrap_or(0);
        checked_add(base, u128::from(offset)).0
    }

    /// The written discriminant `variant`'s counts from, if any, and how
    /// many variants after it `variant` is (rustc's
    /// `discriminant_def_for_variant`).
    pub fn discriminant_def_for_variant(&self, variant: VariantId) -> (Option<AnonConstId>, u32) {
        let variants = &self.hir.enums[self.hir.variants[variant].parent].variants;
        let index = variants
            .iter()
            .position(|&v| v == variant)
            .expect("a variant is its enum's") as u32;
        let mut explicit_index = index;
        let explicit = loop {
            match self.variant_discr(variants[explicit_index as usize]) {
                VariantDiscr::Relative(0) => break None,
                VariantDiscr::Relative(distance) => explicit_index -= distance,
                VariantDiscr::Explicit(anon) => break Some(anon),
            }
        };
        (explicit, index - explicit_index)
    }
}

/// `value` plus one, wrapping around at `isize::MAX` (rustc's
/// `Discr::wrap_incr`).
pub fn wrap_incr(value: i128) -> i128 {
    checked_add(value, 1).0
}

/// `value` plus `n`, wrapping around at `isize::MAX`, and whether it did
/// (rustc's `Discr::checked_add`).
pub fn checked_add(value: i128, n: u128) -> (i128, bool) {
    let max = (1i128 << (POINTER_BITS - 1)) - 1;
    let n = n as i128;
    let overflowed = value > max - n;
    let sum = value.wrapping_add(n);
    (sign_extend(sum as u128, DISCR_SIZE), overflowed)
}
