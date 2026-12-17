//! The prefixes of a place, as rustc's `prefixes.rs` gives them for
//! `PrefixSet::Shallow`: the place, then each place it projects a field
//! of, down to its local or to the first dereference, which is the last.
//! (Borrow conflicts, milestone 5's part 3, add rustc's other sets.)

use crate::mir::{Place, PlaceElem};

pub(super) struct ShallowPrefixes {
    next: Option<Place>,
}

pub(super) fn shallow_prefixes(place: &Place) -> ShallowPrefixes {
    ShallowPrefixes {
        next: Some(place.clone()),
    }
}

impl Iterator for ShallowPrefixes {
    type Item = Place;

    fn next(&mut self) -> Option<Place> {
        let mut cursor = self.next.take()?;
        loop {
            let Some(elem) = cursor.projection.last().cloned() else {
                return Some(cursor);
            };
            let mut base = cursor.clone();
            base.projection.pop();
            match elem {
                PlaceElem::Field(..) => {
                    self.next = Some(base);
                    return Some(cursor);
                }
                PlaceElem::Downcast(_)
                | PlaceElem::Subslice { .. }
                | PlaceElem::ConstantIndex { .. }
                | PlaceElem::Index(_) => cursor = base,
                PlaceElem::Deref => return Some(cursor),
            }
        }
    }
}
