//! Printing witnesses: the values a match misses, written as patterns.

use bluing_hir::hir::Fields;
use bluing_ty::ty::{AdtId, Ty, TyKind};

use super::MatchCx;
use super::ctor::{Bound, Ctor, IntRange, SliceKind};
use super::lower::{int_bits, mask};
use super::usefulness::DeconPat;

/// How many witnesses a message lists before saying how many more there
/// are.
const SHOWN: usize = 3;

impl MatchCx<'_, '_, '_> {
    /// "`A`, `B` and 2 more" for a list of witnesses.
    pub fn witness_list(&mut self, witnesses: &[DeconPat]) -> String {
        let shown: Vec<String> = witnesses
            .iter()
            .take(SHOWN)
            .map(|witness| format!("`{}`", self.print(witness)))
            .collect();
        let more = witnesses.len() - shown.len();
        match shown.as_slice() {
            [only] => only.clone(),
            [init @ .., last] if more == 0 => format!("{} and {last}", init.join(", ")),
            _ => format!("{} and {more} more", shown.join(", ")),
        }
    }

    fn print(&mut self, pat: &DeconPat) -> String {
        match &pat.ctor {
            Ctor::Struct | Ctor::Variant(_) => self.print_adt(pat),
            Ctor::Ref => format!("&{}", self.print(&pat.fields[0])),
            Ctor::Bool(value) => value.to_string(),
            Ctor::IntRange(range) => self.print_range(range, pat.ty),
            Ctor::Slice(slice) => {
                let fields: Vec<String> = pat.fields.iter().map(|f| self.print(f)).collect();
                match slice.kind {
                    SliceKind::FixedLen(_) => format!("[{}]", fields.join(", ")),
                    SliceKind::VarLen(prefix, _) => {
                        let mut parts = fields[..prefix].to_vec();
                        parts.push("..".to_owned());
                        parts.extend_from_slice(&fields[prefix..]);
                        format!("[{}]", parts.join(", "))
                    }
                }
            }
            Ctor::Or => {
                let alternatives: Vec<String> = pat.fields.iter().map(|f| self.print(f)).collect();
                alternatives.join(" | ")
            }
            Ctor::Wildcard | Ctor::Opaque | Ctor::Missing | Ctor::NonExhaustive | Ctor::Never => {
                "_".to_owned()
            }
        }
    }

    fn print_adt(&mut self, pat: &DeconPat) -> String {
        let fields: Vec<String> = pat.fields.iter().map(|f| self.print(f)).collect();
        let hir = self.fcx.cx.hir;
        let (name, shape) = match (&pat.ctor, self.fcx.kind(pat.ty)) {
            (Ctor::Struct, TyKind::Tuple(_)) => {
                return match fields.as_slice() {
                    [only] => format!("({only},)"),
                    _ => format!("({})", fields.join(", ")),
                };
            }
            (Ctor::Struct, TyKind::Adt(AdtId::Struct(id), _)) => {
                (hir.structs[id].name.to_string(), &hir.structs[id].fields)
            }
            (Ctor::Variant(id), TyKind::Adt(AdtId::Enum(parent), _)) => {
                let variant = &hir.variants[*id];
                let name = format!("{}::{}", hir.enums[parent].name, variant.name);
                (name, &variant.fields)
            }
            _ => return "_".to_owned(),
        };
        match shape {
            Fields::Unit => name,
            Fields::Tuple(_) => format!("{name}({})", fields.join(", ")),
            Fields::Record(declared) => {
                let named: Vec<String> = declared
                    .iter()
                    .zip(&fields)
                    .filter(|(_, field)| field.as_str() != "_")
                    .map(|(decl, field)| format!("{}: {field}", decl.name))
                    .collect();
                match (named.is_empty(), named.len() == fields.len()) {
                    (true, _) => format!("{name} {{ .. }}"),
                    (false, true) => format!("{name} {{ {} }}", named.join(", ")),
                    (false, false) => format!("{name} {{ {}, .. }}", named.join(", ")),
                }
            }
        }
    }

    fn print_range(&mut self, range: &IntRange, ty: Ty) -> String {
        let kind = self.fcx.kind(ty);
        if let Bound::Finite(lo) = range.lo
            && range.hi == Bound::Finite(lo).plus_one()
        {
            return self.print_value(&kind, ty, lo);
        }
        let start = match range.lo {
            Bound::Finite(lo) if lo > mask(int_bits(&kind)) => {
                // Past the maximum of `usize`: the values that may not be
                // observed.
                return format!("{}::MAX..", self.fcx.display(ty));
            }
            Bound::Finite(lo) => self.print_value(&kind, ty, lo),
            _ => String::new(),
        };
        match range.hi {
            Bound::PosInfinity | Bound::NegInfinity => format!("{start}.."),
            Bound::Finite(hi) if range.lo == Bound::NegInfinity => {
                format!("..{}", self.print_value(&kind, ty, hi))
            }
            Bound::Finite(hi) => format!("{start}..={}", self.print_value(&kind, ty, hi - 1)),
            Bound::JustAfterMax => format!("{start}..={}", self.print_value(&kind, ty, u128::MAX)),
        }
    }

    /// A biased integer or `char` value, as Rust code.
    fn print_value(&mut self, kind: &TyKind, ty: Ty, value: u128) -> String {
        if let TyKind::Char = kind {
            return match char::from_u32(value as u32) {
                Some(c) => format!("'{}'", c.escape_debug()),
                None => format!("'\\u{{{value:x}}}'"),
            };
        }
        let name = self.fcx.display(ty);
        let bits = int_bits(kind);
        let max = mask(bits);
        match kind {
            TyKind::Int(_) => {
                let raw = value ^ (1 << (bits - 1));
                if value == 0 {
                    format!("{name}::MIN")
                } else if value == max {
                    format!("{name}::MAX")
                } else if raw >> (bits - 1) & 1 == 1 {
                    // Negative: sign-extend the raw bits.
                    let magnitude = (!raw & max) + 1;
                    format!("-{magnitude}_{name}")
                } else {
                    format!("{raw}_{name}")
                }
            }
            _ if value == max => format!("{name}::MAX"),
            _ => format!("{value}_{name}"),
        }
    }
}
