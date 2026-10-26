//! The usefulness algorithm (Maranget's, as rustc implements it): given
//! the rows of patterns a match has, find the values no row matches. Each
//! value found is a witness that the match is not exhaustive.

use bluing_hir::resolve::FieldOwner;
use bluing_ty::ty::{AdtId, Const, Ty, TyKind};

use super::MatchCx;
use super::ctor::{Bound, Ctor, CtorSet, IntRange, SliceKind};

/// A pattern taken apart for the analysis, or a witness built by it.
#[derive(Clone, Debug)]
pub struct DeconPat {
    pub ctor: Ctor,
    /// The subpatterns, one per field of the constructor; for an
    /// or-pattern, the alternatives.
    pub fields: Vec<DeconPat>,
    pub ty: Ty,
}

impl DeconPat {
    pub fn wild(ty: Ty) -> DeconPat {
        DeconPat {
            ctor: Ctor::Wildcard,
            fields: Vec::new(),
            ty,
        }
    }
}

/// One cell of the matrix: a pattern, or a wildcard the analysis made up.
#[derive(Clone, Copy)]
enum Cell<'p> {
    Wild,
    Pat(&'p DeconPat),
}

impl Cell<'_> {
    fn ctor(&self) -> &Ctor {
        match self {
            Cell::Wild => &Ctor::Wildcard,
            Cell::Pat(pat) => &pat.ctor,
        }
    }
}

/// What the analysis knows about the place a column matches.
#[derive(Clone, Copy)]
pub struct Place {
    pub ty: Ty,
    /// Whether the place is known to hold a valid value. Behind a reference
    /// it may not be, so an empty type there still needs an arm.
    pub valid: bool,
    /// Whether this is the value the match is on, not a part of it.
    pub is_scrutinee: bool,
}

impl MatchCx<'_, '_, '_> {
    /// The values of `place` that none of `rows` matches.
    pub fn witnesses(&mut self, rows: &[&DeconPat], place: Place) -> Vec<DeconPat> {
        let rows: Vec<Vec<Cell<'_>>> = rows.iter().map(|&pat| vec![Cell::Pat(pat)]).collect();
        self.compute(rows, &[place])
            .into_iter()
            .map(|mut witness| witness.pop().expect("one column"))
            .collect()
    }

    /// The witnesses for a matrix whose columns are `places`: each is one
    /// pattern per column.
    fn compute(&mut self, rows: Vec<Vec<Cell<'_>>>, places: &[Place]) -> Vec<Vec<DeconPat>> {
        let Some(&place) = places.first() else {
            // No columns left: a row matches everything that is left.
            return if rows.is_empty() {
                vec![Vec::new()]
            } else {
                Vec::new()
            };
        };
        let rows = expand_or_patterns(rows);
        let set = self.ctor_set(place.ty);
        let heads: Vec<&Ctor> = rows
            .iter()
            .map(|row| row[0].ctor())
            .filter(|ctor| !matches!(ctor, Ctor::Wildcard | Ctor::Opaque))
            .collect();
        let split = set.split(&heads);
        let all_missing = split.present.is_empty();
        // `match x {}` on an empty type is fine wherever `x` is.
        let toplevel_exception = place.is_scrutinee && matches!(set, CtorSet::NoConstructors);
        let can_omit_empty = place.valid || toplevel_exception;
        let mut split_ctors = split.present;
        if !(split.missing.is_empty() && (split.missing_empty.is_empty() || place.valid)) {
            split_ctors.push(Ctor::Missing);
        }
        let mut missing = split.missing;
        if !can_omit_empty {
            missing.extend(split.missing_empty);
        }
        // At the top, or when some constructor is present, list the missing
        // constructors; otherwise `_` says it better.
        if !missing.is_empty() && !(place.is_scrutinee || !all_missing) {
            missing = vec![Ctor::Wildcard];
        } else if missing.contains(&Ctor::NonExhaustive) {
            missing = vec![Ctor::NonExhaustive];
        }

        let mut witnesses = Vec::new();
        for ctor in split_ctors {
            let field_tys = match ctor {
                Ctor::Missing => Vec::new(),
                _ => self.field_tys(&ctor, place.ty),
            };
            let arity = field_tys.len();
            let mut sub_places: Vec<Place> = field_tys
                .iter()
                .map(|&ty| Place {
                    ty,
                    valid: place.valid && ctor != Ctor::Ref,
                    is_scrutinee: false,
                })
                .collect();
            sub_places.extend_from_slice(&places[1..]);
            let specialized: Vec<Vec<Cell<'_>>> = rows
                .iter()
                .filter_map(|row| specialize(row, &ctor, arity))
                .collect();
            let found = self.compute(specialized, &sub_places);
            if found.is_empty() {
                continue;
            }
            if ctor == Ctor::Missing {
                for missing_ctor in &missing {
                    let pat = self.wild_from_ctor(missing_ctor.clone(), place.ty);
                    for rest in &found {
                        let mut witness = vec![pat.clone()];
                        witness.extend(rest.iter().cloned());
                        witnesses.push(witness);
                    }
                }
            } else {
                for mut rest in found {
                    let fields: Vec<DeconPat> = rest.drain(..arity).collect();
                    let mut witness = vec![DeconPat {
                        ctor: ctor.clone(),
                        fields,
                        ty: place.ty,
                    }];
                    witness.extend(rest);
                    witnesses.push(witness);
                }
            }
        }
        witnesses
    }

    fn wild_from_ctor(&mut self, ctor: Ctor, ty: Ty) -> DeconPat {
        let fields = match ctor {
            Ctor::Wildcard | Ctor::NonExhaustive | Ctor::Never => Vec::new(),
            _ => self
                .field_tys(&ctor, ty)
                .into_iter()
                .map(DeconPat::wild)
                .collect(),
        };
        DeconPat { ctor, fields, ty }
    }

    /// Every constructor of `ty`.
    fn ctor_set(&mut self, ty: Ty) -> CtorSet {
        use bluing_ty::ty::{IntTy, UintTy};
        match self.fcx.kind(ty) {
            TyKind::Bool => CtorSet::Bool,
            TyKind::Char => CtorSet::Integers(vec![
                IntRange {
                    lo: Bound::Finite(0),
                    hi: Bound::Finite(0xD800),
                },
                IntRange {
                    lo: Bound::Finite(0xE000),
                    hi: Bound::Finite(0x11_0000),
                },
            ]),
            TyKind::Int(IntTy::Isize) => CtorSet::Integers(vec![IntRange {
                lo: Bound::NegInfinity,
                hi: Bound::PosInfinity,
            }]),
            TyKind::Uint(UintTy::Usize) => CtorSet::Integers(vec![IntRange {
                lo: Bound::Finite(0),
                hi: Bound::PosInfinity,
            }]),
            kind @ (TyKind::Int(_) | TyKind::Uint(_)) => {
                let bits = super::lower::int_bits(&kind);
                CtorSet::Integers(vec![IntRange {
                    lo: Bound::Finite(0),
                    hi: Bound::Finite(super::lower::mask(bits)).plus_one(),
                }])
            }
            TyKind::Slice(element) => CtorSet::Slice {
                array_len: None,
                element_is_empty: self.is_uninhabited(element),
            },
            TyKind::Array(element, len) => CtorSet::Slice {
                array_len: match len {
                    Const::Value(len) => usize::try_from(len).ok(),
                    _ => None,
                },
                element_is_empty: self.is_uninhabited(element),
            },
            TyKind::Adt(AdtId::Enum(id), substs) => {
                let variants = self.fcx.cx.hir.enums[id].variants.clone();
                if variants.is_empty() {
                    return CtorSet::NoConstructors;
                }
                let variants = variants
                    .into_iter()
                    .map(|variant| {
                        let owner = FieldOwner::Variant(variant);
                        (variant, self.fields_uninhabited(owner, substs, false))
                    })
                    .collect();
                CtorSet::Variants(variants)
            }
            TyKind::Adt(AdtId::Struct(_), _) | TyKind::Tuple(_) => CtorSet::Struct {
                empty: self.is_uninhabited(ty),
            },
            TyKind::Ref(..) => CtorSet::Ref,
            TyKind::Never => CtorSet::NoConstructors,
            _ => CtorSet::Unlistable,
        }
    }

    /// The types of the fields of `ctor` as a constructor of `ty`.
    pub fn field_tys(&mut self, ctor: &Ctor, ty: Ty) -> Vec<Ty> {
        match (ctor, self.fcx.kind(ty)) {
            (Ctor::Struct, TyKind::Tuple(list)) => self.fcx.cx.interner.tys(list).to_vec(),
            (Ctor::Struct, TyKind::Adt(AdtId::Struct(id), substs)) => {
                self.owner_field_tys(FieldOwner::Struct(id), substs)
            }
            (Ctor::Variant(id), TyKind::Adt(_, substs)) => {
                self.owner_field_tys(FieldOwner::Variant(*id), substs)
            }
            (Ctor::Ref, TyKind::Ref(_, pointee, _)) => vec![pointee],
            (Ctor::Slice(slice), TyKind::Array(element, _) | TyKind::Slice(element)) => {
                vec![element; slice.arity()]
            }
            _ => Vec::new(),
        }
    }
}

/// Replaces rows whose first pattern is an or-pattern by one row per
/// alternative.
fn expand_or_patterns(rows: Vec<Vec<Cell<'_>>>) -> Vec<Vec<Cell<'_>>> {
    let mut expanded = Vec::with_capacity(rows.len());
    let mut stack: Vec<Vec<Cell<'_>>> = rows.into_iter().rev().collect();
    while let Some(row) = stack.pop() {
        match row[0] {
            Cell::Pat(pat) if pat.ctor == Ctor::Or => {
                for alternative in pat.fields.iter().rev() {
                    let mut alt_row = vec![Cell::Pat(alternative)];
                    alt_row.extend_from_slice(&row[1..]);
                    stack.push(alt_row);
                }
            }
            Cell::Pat(pat) if pat.ctor == Ctor::Wildcard => {
                let mut wild_row = row;
                wild_row[0] = Cell::Wild;
                expanded.push(wild_row);
            }
            _ => expanded.push(row),
        }
    }
    expanded
}

/// The row for the values `ctor` builds, if the row's first pattern covers
/// them: that pattern's fields (wildcards for a wildcard) and the rest.
fn specialize<'p>(row: &[Cell<'p>], ctor: &Ctor, arity: usize) -> Option<Vec<Cell<'p>>> {
    let mut specialized = match row[0] {
        Cell::Wild => vec![Cell::Wild; arity],
        Cell::Pat(pat) => {
            if !ctor.is_covered_by(&pat.ctor) {
                return None;
            }
            match (&pat.ctor, ctor) {
                // A variable-length slice pattern stretches to the split
                // length with wildcards in its middle.
                (Ctor::Slice(own), Ctor::Slice(_)) if matches!(own.kind, SliceKind::VarLen(..)) => {
                    let SliceKind::VarLen(prefix, _) = own.kind else {
                        unreachable!("matched above")
                    };
                    let mut fields: Vec<Cell<'p>> =
                        pat.fields[..prefix].iter().map(Cell::Pat).collect();
                    fields.extend(std::iter::repeat_n(Cell::Wild, arity - own.arity()));
                    fields.extend(pat.fields[prefix..].iter().map(Cell::Pat));
                    fields
                }
                _ => pat.fields.iter().map(Cell::Pat).collect(),
            }
        }
    };
    specialized.extend_from_slice(&row[1..]);
    Some(specialized)
}
