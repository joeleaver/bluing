//! Taking a checked pattern apart into constructors and fields, with the
//! checks that need final types: range patterns that are empty or of a type
//! without an order, and constants whose values the analysis needs.

use bluing_base::{Code, TextRange};
use bluing_hir::body::{BodyOwner, Expr, ExprId, Literal, Pat, PatId, PathExpr, UnaryOp};
use bluing_hir::resolve::{FieldOwner, Res};
use bluing_hir::{ConstId, DefId};
use bluing_ty::ty::{Const, IntTy, Mutability, Ty, TyKind, UintTy};

use super::MatchCx;
use super::ctor::{Bound, Ctor, IntRange, Slice, SliceKind};
use super::usefulness::DeconPat;
use crate::pat::spread;
use crate::results::AssocValue;

/// The value of a literal or constant in a pattern, as the analysis needs
/// it.
enum Value {
    Bool(bool),
    /// An integer or `char`, biased as in [`Bound`].
    Int(u128),
    Float(f64),
    /// A string, float or other value the analysis does not look into.
    Opaque,
}

impl MatchCx<'_, '_, '_> {
    /// Takes apart a pattern, including the references default binding
    /// modes dereference.
    pub fn lower_pat(&mut self, pat: PatId) -> DeconPat {
        let ty = self.fcx.results.pat_tys[pat];
        let mut lowered = self.lower_pat_kind(pat, ty);
        if let Some(outer) = self.fcx.results.pat_adjustments.get(pat) {
            for &ty in outer.clone().iter().rev() {
                lowered = DeconPat {
                    ctor: Ctor::Ref,
                    fields: vec![lowered],
                    ty,
                };
            }
        }
        lowered
    }

    fn lower_pat_kind(&mut self, pat: PatId, ty: Ty) -> DeconPat {
        if matches!(self.fcx.kind(ty), TyKind::Error) {
            self.tainted = true;
        }
        let body = self.fcx.body;
        let range = self.fcx.pat_range(pat);
        let ctor = |ctor: Ctor, fields: Vec<DeconPat>| DeconPat { ctor, fields, ty };
        match &body.pats[pat] {
            Pat::Missing => {
                self.tainted = true;
                DeconPat::wild(ty)
            }
            Pat::Wild => DeconPat::wild(ty),
            &Pat::Bind {
                local,
                subpat: None,
                ..
            } => {
                self.check_binding_name(pat, local, ty);
                DeconPat::wild(ty)
            }
            Pat::Bind {
                subpat: Some(subpat),
                ..
            } => self.lower_pat(*subpat),
            Pat::Tuple { elements, rest } => {
                let fields = self.spread_fields(&Ctor::Struct, ty, elements, *rest);
                ctor(Ctor::Struct, fields)
            }
            Pat::TupleStruct { elements, rest, .. } => match self.owner_ctor(pat) {
                Some(owner_ctor) => {
                    let fields = self.spread_fields(&owner_ctor, ty, elements, *rest);
                    ctor(owner_ctor, fields)
                }
                None => DeconPat::wild(ty),
            },
            Pat::Struct { fields, .. } => match self.owner_ctor(pat) {
                Some(owner_ctor) => {
                    let mut lowered: Vec<DeconPat> = self
                        .field_tys(&owner_ctor, ty)
                        .into_iter()
                        .map(DeconPat::wild)
                        .collect();
                    let owner = self.fcx.results.pat_owners[pat];
                    for field in fields {
                        if let Some(index) = self.fcx.field_index(owner, &field.name)
                            && index < lowered.len()
                        {
                            lowered[index] = self.lower_pat(field.pat);
                        }
                    }
                    ctor(owner_ctor, lowered)
                }
                None => DeconPat::wild(ty),
            },
            Pat::Path(expr) => match self.owner_ctor(pat) {
                Some(owner_ctor) => ctor(owner_ctor, Vec::new()),
                None => self.value_pat(*expr, ty),
            },
            Pat::Lit(expr) => match &body.exprs[*expr] {
                Expr::Literal(Literal::ByteStr(bytes)) => self.byte_str_pat(bytes, ty),
                _ => self.value_pat(*expr, ty),
            },
            Pat::Range {
                start,
                end,
                inclusive,
            } => self.range_pat(range, ty, *start, *end, *inclusive),
            Pat::Ref { pat: inner, .. } => ctor(Ctor::Ref, vec![self.lower_pat(*inner)]),
            Pat::Slice {
                prefix,
                rest,
                suffix,
            } => {
                let array_len = match self.fcx.kind(ty) {
                    TyKind::Array(_, Const::Value(len)) => usize::try_from(len).ok(),
                    _ => None,
                };
                let kind = match rest {
                    Some(_) => SliceKind::VarLen(prefix.len(), suffix.len()),
                    None => SliceKind::FixedLen(prefix.len()),
                };
                // A length that does not fit the array was reported.
                if let Some(len) = array_len
                    && !match kind {
                        SliceKind::FixedLen(fixed) => fixed == len,
                        SliceKind::VarLen(prefix, suffix) => prefix + suffix <= len,
                    }
                {
                    self.tainted = true;
                    return DeconPat::wild(ty);
                }
                let fields = prefix
                    .iter()
                    .chain(suffix)
                    .map(|&element| self.lower_pat(element))
                    .collect();
                ctor(Ctor::Slice(Slice::new(array_len, kind)), fields)
            }
            Pat::Or(alternatives) => {
                let alternatives = alternatives
                    .iter()
                    .map(|&alternative| self.lower_pat(alternative))
                    .collect();
                ctor(Ctor::Or, alternatives)
            }
        }
    }

    /// The constructor of the struct or variant a pattern matches.
    fn owner_ctor(&mut self, pat: PatId) -> Option<Ctor> {
        match self.fcx.results.pat_owners.get(pat) {
            Some(FieldOwner::Struct(_)) => Some(Ctor::Struct),
            Some(&FieldOwner::Variant(id)) => Some(Ctor::Variant(id)),
            None => None,
        }
    }

    /// The fields of a tuple or tuple struct pattern with `..` at `rest`:
    /// wildcards for the elements `..` stands for.
    fn spread_fields(
        &mut self,
        ctor: &Ctor,
        ty: Ty,
        elements: &[PatId],
        rest: Option<usize>,
    ) -> Vec<DeconPat> {
        let mut fields: Vec<DeconPat> = self
            .field_tys(ctor, ty)
            .into_iter()
            .map(DeconPat::wild)
            .collect();
        let len = fields.len();
        for (position, index) in spread(elements.len(), rest, len).enumerate() {
            if index < len {
                fields[index] = self.lower_pat(elements[position]);
            } else {
                self.tainted = true;
            }
        }
        fields
    }

    /// A literal or constant pattern.
    fn value_pat(&mut self, expr: ExprId, ty: Ty) -> DeconPat {
        let Some(value) = self.value(expr, ty) else {
            self.tainted = true;
            return DeconPat::wild(ty);
        };
        let ctor = match value {
            Value::Bool(value) => Ctor::Bool(value),
            Value::Int(value) => Ctor::IntRange(IntRange::single(value)),
            Value::Float(_) | Value::Opaque => Ctor::Opaque,
        };
        // A string is a reference to a `str` the analysis cannot look into.
        if let TyKind::Ref(_, pointee, _) = self.fcx.kind(ty) {
            let inner = DeconPat {
                ctor,
                fields: Vec::new(),
                ty: pointee,
            };
            return DeconPat {
                ctor: Ctor::Ref,
                fields: vec![inner],
                ty,
            };
        }
        DeconPat {
            ctor,
            fields: Vec::new(),
            ty,
        }
    }

    /// `b"..."`: a reference to an array (or slice) of bytes.
    fn byte_str_pat(&mut self, bytes: &[u8], ty: Ty) -> DeconPat {
        let TyKind::Ref(_, pointee, _) = self.fcx.kind(ty) else {
            self.tainted = true;
            return DeconPat::wild(ty);
        };
        let (array_len, element) = match self.fcx.kind(pointee) {
            TyKind::Array(element, _) => (Some(bytes.len()), element),
            TyKind::Slice(element) => (None, element),
            _ => {
                self.tainted = true;
                return DeconPat::wild(ty);
            }
        };
        let fields = bytes
            .iter()
            .map(|&byte| DeconPat {
                ctor: Ctor::IntRange(IntRange::single(byte.into())),
                fields: Vec::new(),
                ty: element,
            })
            .collect();
        let slice = Slice::new(array_len, SliceKind::FixedLen(bytes.len()));
        let inner = DeconPat {
            ctor: Ctor::Slice(slice),
            fields,
            ty: pointee,
        };
        DeconPat {
            ctor: Ctor::Ref,
            fields: vec![inner],
            ty,
        }
    }

    fn range_pat(
        &mut self,
        range: TextRange,
        ty: Ty,
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
    ) -> DeconPat {
        let kind = self.fcx.kind(ty);
        if !matches!(
            kind,
            TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) | TyKind::Error
        ) {
            let message = format!(
                "only `char` and numeric types are allowed in range patterns, found `{}`",
                self.fcx.display(ty)
            );
            self.fcx.error(range, Code::Pattern, message);
            self.tainted = true;
            return DeconPat::wild(ty);
        }
        let bound_value = |this: &mut Self, bound: Option<ExprId>| match bound {
            Some(bound) => this.value(bound, ty).map(Some),
            None => Some(None),
        };
        let (Some(start), Some(end)) = (bound_value(self, start), bound_value(self, end)) else {
            self.tainted = true;
            return DeconPat::wild(ty);
        };
        let empty_message = if inclusive {
            "lower bound for range pattern must be less than or equal to upper bound"
        } else {
            "lower bound for range pattern must be less than upper bound"
        };
        let ctor = if let TyKind::Float(_) = kind {
            if let (Some(Value::Float(lo)), Some(Value::Float(hi))) = (start, end)
                && (lo > hi || (lo == hi && !inclusive))
            {
                self.fcx.error(range, Code::Pattern, empty_message);
            }
            Ctor::Opaque
        } else {
            let (min, max) = int_bounds(&kind);
            let lo = match start {
                Some(Value::Int(value)) => Bound::Finite(value),
                _ => min,
            };
            let hi = match end {
                Some(Value::Int(value)) if inclusive => Bound::Finite(value).plus_one(),
                Some(Value::Int(value)) => Bound::Finite(value),
                _ => max,
            };
            let int_range = IntRange { lo, hi };
            if int_range.is_empty() {
                self.fcx.error(range, Code::Pattern, empty_message);
                self.tainted = true;
                return DeconPat::wild(ty);
            }
            Ctor::IntRange(int_range)
        };
        DeconPat {
            ctor,
            fields: Vec::new(),
            ty,
        }
    }

    /// The value of a literal, negated literal or constant in a pattern, of
    /// type `ty`. `None` after reporting an error.
    fn value(&mut self, expr: ExprId, ty: Ty) -> Option<Value> {
        let body = self.fcx.body;
        let (literal, negated) = match &body.exprs[expr] {
            Expr::Literal(literal) => (literal, false),
            Expr::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => match &body.exprs[*inner] {
                Expr::Literal(literal) => (literal, true),
                _ => return None,
            },
            Expr::Path(PathExpr::Item(path)) => {
                let id = match self.fcx.results.assoc_values.get(expr) {
                    Some(&AssocValue::Const(id)) => id,
                    _ => match body.path_res(path) {
                        Some(res) if res.unresolved_segments == 0 => match res.base {
                            Res::Def(DefId::Const(id)) => id,
                            _ => return None,
                        },
                        _ => return None,
                    },
                };
                let range = self.fcx.expr_range(expr);
                return self.const_value(range, id, ty);
            }
            _ => return None,
        };
        literal_value(&self.fcx.cx.interner.kind(ty).clone(), literal, negated)
    }

    /// The value of a constant used in a pattern. Constants whose value is
    /// not a literal need constant evaluation (milestone 3d), and constants
    /// of other types than primitives and `&str` need `PartialEq` impls
    /// checked (milestone 3c); both are reported as not supported yet.
    fn const_value(&mut self, range: TextRange, id: ConstId, ty: Ty) -> Option<Value> {
        if let bluing_hir::hir::Container::Trait(_) = self.fcx.cx.hir.consts[id].container {
            let message = "constants of traits in patterns are not supported yet";
            self.fcx.error(range, Code::NotYetSupported, message);
            self.tainted = true;
            return None;
        }
        let kind = self.fcx.kind(ty);
        let opaque = match &kind {
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) => false,
            TyKind::Float(_) => false,
            TyKind::Ref(_, pointee, Mutability::Not)
                if matches!(self.fcx.kind(*pointee), TyKind::Str) =>
            {
                true
            }
            TyKind::Error => return None,
            _ => {
                let message = format!(
                    "constants of type `{}` in patterns are not supported yet",
                    self.fcx.display(ty)
                );
                self.fcx.error(range, Code::NotYetSupported, message);
                self.tainted = true;
                return None;
            }
        };
        if opaque {
            return Some(Value::Opaque);
        }
        let value = self.bodies.get(&BodyOwner::Const(id)).and_then(|body| {
            let (literal, negated) = match &body.exprs[body.root] {
                Expr::Literal(literal) => (literal, false),
                Expr::Unary {
                    op: UnaryOp::Neg,
                    expr,
                } => match &body.exprs[*expr] {
                    Expr::Literal(literal) => (literal, true),
                    _ => return None,
                },
                _ => return None,
            };
            literal_value(&kind, literal, negated)
        });
        if value.is_none() {
            let message = "constants in patterns whose value is not a literal need constant evaluation, which is not supported yet";
            self.fcx.error(range, Code::NotYetSupported, message);
            self.tainted = true;
        }
        value
    }
}

/// The value of `literal` (negated with `negated`) as a value of type
/// `kind`.
fn literal_value(kind: &TyKind, literal: &Literal, negated: bool) -> Option<Value> {
    Some(match literal {
        Literal::Bool(value) => Value::Bool(*value),
        Literal::Char(c) => Value::Int(u32::from(*c).into()),
        Literal::Byte(byte) => Value::Int((*byte).into()),
        Literal::Int { value, .. } => Value::Int(biased(kind, *value, negated)),
        Literal::Float { text, .. } => {
            let value: f64 = text.parse().ok()?;
            Value::Float(if negated { -value } else { value })
        }
        Literal::Str(_) | Literal::ByteStr(_) => Value::Opaque,
    })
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

/// An integer with magnitude `value` (negated with `negated`) as a value of
/// type `kind`, biased so signed values order as unsigned ones.
fn biased(kind: &TyKind, value: u128, negated: bool) -> u128 {
    let bits = int_bits(kind);
    match kind {
        TyKind::Int(_) => {
            let signed = if negated { value.wrapping_neg() } else { value };
            (signed & mask(bits)) ^ (1 << (bits - 1))
        }
        _ => value & mask(bits),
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
