//! Places: a local and the projections into it.

use bluing_hir::VariantId;
use bluing_ty::ty::{Const, Interner, Ty, TyKind};

use super::{Local, LocalDecl};

/// A memory location: a local, or a part of what it holds or points to.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    pub local: Local,
    pub projection: Vec<PlaceElem>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum PlaceElem {
    /// What a reference or raw pointer points to.
    Deref,
    /// A field of a struct, tuple or variant, with the field's type.
    Field(usize, Ty),
    /// The element of an array or slice at the index in the local.
    Index(Local),
    /// The element of an array or slice at `offset`, from the end if
    /// `from_end`, in one known to have at least `min_length` elements:
    /// what a slice pattern matches.
    ConstantIndex {
        offset: u64,
        min_length: u64,
        from_end: bool,
    },
    /// The elements from `from` to `to`, or to the end but `to` if
    /// `from_end` (a slice's `..` in a slice pattern).
    Subslice { from: u64, to: u64, from_end: bool },
    /// The value as the given variant of its enum, for its fields.
    Downcast(VariantId),
}

impl Place {
    pub fn local(local: Local) -> Place {
        Place {
            local,
            projection: Vec::new(),
        }
    }

    /// The place with `elem` projected after its projections.
    pub fn project(&self, elem: PlaceElem) -> Place {
        let mut place = self.clone();
        place.projection.push(elem);
        place
    }

    /// The local, if the place is one without projections.
    pub fn as_local(&self) -> Option<Local> {
        self.projection.is_empty().then_some(self.local)
    }

    /// Whether the place is behind a dereference.
    pub fn is_indirect(&self) -> bool {
        self.projection.contains(&PlaceElem::Deref)
    }

    /// The prefixes of the place, longest last, each with the projection
    /// that extends it.
    pub fn iter_projections(&self) -> impl DoubleEndedIterator<Item = (Place, &PlaceElem)> {
        self.projection.iter().enumerate().map(|(index, elem)| {
            let prefix = Place {
                local: self.local,
                projection: self.projection[..index].to_vec(),
            };
            (prefix, elem)
        })
    }

    pub fn ty(&self, local_decls: &[LocalDecl], interner: &mut Interner) -> PlaceTy {
        let start = PlaceTy::from_ty(local_decls[self.local.index()].ty);
        self.projection
            .iter()
            .fold(start, |ty, elem| ty.projection_ty(elem, interner))
    }
}

/// The type of a place, and the variant it was downcast to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlaceTy {
    pub ty: Ty,
    pub variant: Option<VariantId>,
}

impl PlaceTy {
    pub fn from_ty(ty: Ty) -> PlaceTy {
        PlaceTy { ty, variant: None }
    }

    /// The type of the place `elem` projects this one to. The projection
    /// must apply to it (the validator checks that).
    pub fn projection_ty(self, elem: &PlaceElem, interner: &mut Interner) -> PlaceTy {
        match *elem {
            PlaceElem::Deref => match interner.kind(self.ty) {
                TyKind::Ref(_, pointee, _) | TyKind::RawPtr(pointee, _) => {
                    PlaceTy::from_ty(*pointee)
                }
                other => unreachable!("a dereference of {other:?}"),
            },
            PlaceElem::Field(_, ty) => PlaceTy::from_ty(ty),
            PlaceElem::Index(_) | PlaceElem::ConstantIndex { .. } => {
                PlaceTy::from_ty(element_ty(interner, self.ty))
            }
            PlaceElem::Subslice { from, to, from_end } => {
                let ty = match interner.kind(self.ty).clone() {
                    TyKind::Slice(_) => self.ty,
                    TyKind::Array(element, Const::Value(_)) if !from_end => {
                        interner.intern(TyKind::Array(element, Const::Value(u128::from(to - from))))
                    }
                    other => unreachable!("a subslice of {other:?}"),
                };
                PlaceTy::from_ty(ty)
            }
            PlaceElem::Downcast(variant) => PlaceTy {
                ty: self.ty,
                variant: Some(variant),
            },
        }
    }
}

/// The element type of an array or slice.
pub fn element_ty(interner: &Interner, ty: Ty) -> Ty {
    match interner.kind(ty) {
        TyKind::Array(element, _) | TyKind::Slice(element) => *element,
        other => unreachable!("an index into {other:?}"),
    }
}
