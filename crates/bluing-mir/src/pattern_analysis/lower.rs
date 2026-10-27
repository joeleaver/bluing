//! Taking a THIR pattern apart into constructors and fields (rustc's
//! `RustcPatCtxt::lower_pat`).

use bluing_ty::ty::{Const, IntTy, Ty, TyKind, UintTy};

use super::PatCx;
use super::ctor::{Bound, Ctor, IntRange, Slice, SliceKind};
use super::usefulness::DeconPat;
use crate::thir::{ConstValue, FieldPat, Pat, PatKind};

impl PatCx<'_, '_> {
    /// Takes apart `pat`, which has no errors.
    pub fn lower_pat(&mut self, pat: &Pat) -> DeconPat {
        let ty = pat.ty;
        let ctor = |ctor: Ctor, fields: Vec<DeconPat>| DeconPat { ctor, fields, ty };
        match &pat.kind {
            PatKind::Wild
            | PatKind::Binding {
                subpattern: None, ..
            } => DeconPat::wild(ty),
            PatKind::Binding {
                subpattern: Some(subpattern),
                ..
            } => self.lower_pat(subpattern),
            PatKind::Leaf { subpatterns } => {
                let fields = self.fields(&Ctor::Struct, ty, subpatterns);
                ctor(Ctor::Struct, fields)
            }
            PatKind::Variant {
                variant,
                subpatterns,
                ..
            } => {
                let variant_ctor = Ctor::Variant(*variant);
                let fields = self.fields(&variant_ctor, ty, subpatterns);
                ctor(variant_ctor, fields)
            }
            PatKind::Deref { subpattern } => ctor(Ctor::Ref, vec![self.lower_pat(subpattern)]),
            PatKind::Constant { value } => {
                let kind = self.kind(ty);
                ctor(value_ctor(&kind, value), Vec::new())
            }
            PatKind::Range { lo, hi, inclusive } => {
                let kind = self.kind(ty);
                ctor(
                    range_ctor(&kind, lo.as_ref(), hi.as_ref(), *inclusive),
                    Vec::new(),
                )
            }
            PatKind::Array {
                prefix,
                slice,
                suffix,
            }
            | PatKind::Slice {
                prefix,
                slice,
                suffix,
            } => {
                let array_len = match self.kind(ty) {
                    TyKind::Array(_, Const::Value(len)) => usize::try_from(len).ok(),
                    _ => None,
                };
                let kind = match slice {
                    Some(_) => SliceKind::VarLen(prefix.len(), suffix.len()),
                    None => SliceKind::FixedLen(prefix.len()),
                };
                let fields = prefix
                    .iter()
                    .chain(suffix)
                    .map(|element| self.lower_pat(element))
                    .collect();
                ctor(Ctor::Slice(Slice::new(array_len, kind)), fields)
            }
            PatKind::Or { pats } => {
                let alternatives = pats.iter().map(|pat| self.lower_pat(pat)).collect();
                ctor(Ctor::Or, alternatives)
            }
            PatKind::Error => unreachable!("patterns with errors are not analyzed"),
        }
    }

    /// The fields of `ctor` as a constructor of `ty`: wildcards but for
    /// those `subpatterns` match.
    fn fields(&mut self, ctor: &Ctor, ty: Ty, subpatterns: &[FieldPat]) -> Vec<DeconPat> {
        let mut fields: Vec<DeconPat> = self
            .field_tys(ctor, ty)
            .into_iter()
            .map(DeconPat::wild)
            .collect();
        for field in subpatterns {
            fields[field.field] = self.lower_pat(&field.pattern);
        }
        fields
    }
}

/// The constructor of a constant of type `kind`: strings and floats are
/// values the analysis does not look into.
fn value_ctor(kind: &TyKind, value: &ConstValue) -> Ctor {
    match value {
        ConstValue::Bool(value) => Ctor::Bool(*value),
        ConstValue::Char(_) | ConstValue::Int(_) => {
            Ctor::IntRange(IntRange::single(biased(kind, value)))
        }
        ConstValue::Float(_) | ConstValue::Str(_) => Ctor::Opaque,
        ConstValue::ByteStr(_) => unreachable!("THIR matches byte strings by their bytes"),
    }
}

/// The constructor of a range pattern (which THIR checked is not empty).
fn range_ctor(
    kind: &TyKind,
    lo: Option<&ConstValue>,
    hi: Option<&ConstValue>,
    inclusive: bool,
) -> Ctor {
    if let TyKind::Float(_) = kind {
        return Ctor::Opaque;
    }
    let (min, max) = int_bounds(kind);
    let lo = lo.map_or(min, |lo| Bound::Finite(biased(kind, lo)));
    let hi = match hi {
        Some(hi) if inclusive => Bound::Finite(biased(kind, hi)).plus_one(),
        Some(hi) => Bound::Finite(biased(kind, hi)),
        None => max,
    };
    Ctor::IntRange(IntRange { lo, hi })
}

/// The number of bits of an integer type; `usize` and `isize` are 32 bits
/// on wasm32.
pub fn int_bits(kind: &TyKind) -> u32 {
    match kind {
        TyKind::Int(IntTy::I8) | TyKind::Uint(UintTy::U8) => 8,
        TyKind::Int(IntTy::I16) | TyKind::Uint(UintTy::U16) => 16,
        TyKind::Int(IntTy::I32 | IntTy::Isize) | TyKind::Uint(UintTy::U32 | UintTy::Usize) => 32,
        TyKind::Int(IntTy::I64) | TyKind::Uint(UintTy::U64) => 64,
        _ => 128,
    }
}

pub fn mask(bits: u32) -> u128 {
    u128::MAX >> (128 - bits)
}

/// An integer or `char` constant of type `kind`, biased so signed values
/// order as unsigned ones.
fn biased(kind: &TyKind, value: &ConstValue) -> u128 {
    match (kind, value) {
        (_, ConstValue::Char(c)) => u32::from(*c).into(),
        (TyKind::Int(_), ConstValue::Int(bits)) => bits ^ (1 << (int_bits(kind) - 1)),
        (_, ConstValue::Int(bits)) => *bits,
        (_, other) => unreachable!("an integer pattern constant {other:?}"),
    }
}

/// The bounds of every value of an integer or `char` type: `isize` and
/// `usize` extend to infinity, as their extremes may not be observed.
fn int_bounds(kind: &TyKind) -> (Bound, Bound) {
    match kind {
        TyKind::Char => (Bound::Finite(0), Bound::Finite(0x11_0000)),
        TyKind::Int(IntTy::Isize) => (Bound::NegInfinity, Bound::PosInfinity),
        TyKind::Uint(UintTy::Usize) => (Bound::Finite(0), Bound::PosInfinity),
        _ => (
            Bound::Finite(0),
            Bound::Finite(mask(int_bits(kind))).plus_one(),
        ),
    }
}
