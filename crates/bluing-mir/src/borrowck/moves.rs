//! Whether what an access needs is initialized, as rustc's borrow checker
//! checks it (`check_if_full_path_is_moved`,
//! `check_if_path_or_subpath_is_moved`, `check_if_assigned_path_is_moved`):
//! a place is usable if its closest move path, and every path under it,
//! may not be uninitialized; assigning needs initialized only what the
//! assignment goes through.

use bluing_base::TextRange;
use bluing_ty::ty::TyKind;

use super::prefixes::shallow_prefixes;
use super::{BorrowckDomain, InitializationRequiringAction, MirBorrowckCtxt};
use crate::dataflow::move_paths::{LookupResult, MovePathIndex};
use crate::mir::{Location, Place, PlaceElem};

impl MirBorrowckCtxt<'_, '_> {
    /// Reports a use of `place` whose closest move path may be
    /// uninitialized: moved out of `a.b.c` and using `a.b.c` or `a.b.c.d`,
    /// or `(a.b.c: &_)` uninitialized and using `*a.b.c`. A field of a
    /// place may be initialized while the place is not, so the closest
    /// path, not its ancestors, decides.
    pub(super) fn check_if_full_path_is_moved(
        &mut self,
        location: Location,
        action: InitializationRequiringAction,
        (place, range): (&Place, TextRange),
        state: &BorrowckDomain,
    ) {
        let (prefix, mpi) = self.move_path_closest_to(place);
        if state.uninits.contains(mpi) {
            self.report_use_of_moved_or_uninitialized(
                location,
                action,
                (&prefix, place, range),
                mpi,
            );
        }
    }

    /// A subslice of an array is several move paths: reports the first
    /// element it overlaps that may be uninitialized, in part or whole.
    fn check_if_subslice_element_is_moved(
        &mut self,
        location: Location,
        action: InitializationRequiringAction,
        (place, range): (&Place, TextRange),
        state: &BorrowckDomain,
        from: u64,
        to: u64,
    ) {
        let Some(mpi) = self.move_path_for_place(place) else {
            return;
        };
        for child in self.move_data.children(mpi).collect::<Vec<_>>() {
            let last = self.move_data.move_paths[child.index()]
                .place
                .projection
                .last();
            let Some(&PlaceElem::ConstantIndex {
                offset,
                from_end: false,
                ..
            }) = last
            else {
                continue;
            };
            if (from..to).contains(&offset) {
                let uninit = (self.move_data)
                    .find_in_move_path_or_its_descendants(child, |mpi| state.uninits.contains(mpi));
                if let Some(uninit) = uninit {
                    self.report_use_of_moved_or_uninitialized(
                        location,
                        action,
                        (place, place, range),
                        uninit,
                    );
                    // Don't bother finding other problems.
                    return;
                }
            }
        }
    }

    /// Also reports a use of `place` when part of it may be uninitialized
    /// (moved out of `a.b.c`, using `a` or `a.b`), but not when another
    /// part is (`a.b.d`).
    pub(super) fn check_if_path_or_subpath_is_moved(
        &mut self,
        location: Location,
        action: InitializationRequiringAction,
        (place, range): (&Place, TextRange),
        state: &BorrowckDomain,
    ) {
        self.check_if_full_path_is_moved(location, action, (place, range), state);
        if let Some((
            PlaceElem::Subslice {
                from,
                to,
                from_end: false,
            },
            base_projection,
        )) = place.projection.split_last()
        {
            let base = Place {
                local: place.local,
                projection: base_projection.to_vec(),
            };
            let base_ty = base.ty(&self.body.local_decls, &mut self.cx.interner).ty;
            if let TyKind::Array(..) = self.cx.interner.kind(base_ty) {
                let (from, to) = (*from, *to);
                self.check_if_subslice_element_is_moved(
                    location,
                    action,
                    (&base, range),
                    state,
                    from,
                    to,
                );
                return;
            }
        }
        if let Some(mpi) = self.move_path_for_place(place) {
            let uninit = (self.move_data)
                .find_in_move_path_or_its_descendants(mpi, |mpi| state.uninits.contains(mpi));
            if let Some(uninit) = uninit {
                self.report_use_of_moved_or_uninitialized(
                    location,
                    action,
                    (place, place, range),
                    uninit,
                );
            }
        }
    }

    /// The closest place to `place` with a move path, and the path: every
    /// local has one, as borrow checking keeps every type.
    fn move_path_closest_to(&self, place: &Place) -> (Place, MovePathIndex) {
        match self.move_data.rev_lookup.find(place) {
            LookupResult::Parent(Some(mpi)) | LookupResult::Exact(mpi) => {
                (self.move_data.move_paths[mpi.index()].place.clone(), mpi)
            }
            LookupResult::Parent(None) => unreachable!("every local has a move path"),
        }
    }

    /// The move path of `place` itself, if it has one.
    fn move_path_for_place(&self, place: &Place) -> Option<MovePathIndex> {
        match self.move_data.rev_lookup.find(place) {
            LookupResult::Parent(_) => None,
            LookupResult::Exact(mpi) => Some(mpi),
        }
    }

    /// Assigning to `place` needs initialized what it goes through: the
    /// pointer it dereferences, and, as long as Rust rejects partial
    /// initialization, the struct or tuple whose field it is.
    pub(super) fn check_if_assigned_path_is_moved(
        &mut self,
        location: Location,
        (place, range): (&Place, TextRange),
        state: &BorrowckDomain,
    ) {
        for (base, elem) in place.iter_projections().rev() {
            match elem {
                // Assigning to `P[i]` needs `P` valid, which a later
                // projection checks; to a variant, what assigning to `P`
                // needs.
                PlaceElem::Index(_) | PlaceElem::ConstantIndex { .. } | PlaceElem::Downcast(_) => {}
                // Assigning to `*P` needs `P` initialized; nothing further.
                PlaceElem::Deref => {
                    self.check_if_full_path_is_moved(
                        location,
                        InitializationRequiringAction::Use,
                        (&base, range),
                        state,
                    );
                    break;
                }
                PlaceElem::Subslice { .. } => unreachable!("no assignment to a subslice"),
                // With a destructor, assigning to `P.f` would need `P`
                // initialized; no type has one until `Drop` (milestone 6).
                PlaceElem::Field(..) => {
                    let base_ty = base.ty(&self.body.local_decls, &mut self.cx.interner).ty;
                    if let TyKind::Adt(..) | TyKind::Tuple(_) = self.cx.interner.kind(base_ty) {
                        self.check_parent_of_field(location, &base, range, state);
                    }
                }
            }
        }
    }

    /// Until Rust reads the initialized parts of a partly initialized
    /// struct (rust-lang/rust#21232), it rejects writing a field of one
    /// that is not wholly initialized (`let mut s; s.x = V;`, or after
    /// `drop(s)`), but not reinitializing a field moved out of
    /// (`drop(s.x); s.x = V;`): reports the shortest uninitialized prefix
    /// of `base` short of a dereference.
    fn check_parent_of_field(
        &mut self,
        location: Location,
        base: &Place,
        range: TextRange,
        state: &BorrowckDomain,
    ) {
        let mut shortest_uninit_seen = None;
        for prefix in shallow_prefixes(base) {
            let Some(mpi) = self.move_path_for_place(&prefix) else {
                continue;
            };
            if state.uninits.contains(mpi) {
                shortest_uninit_seen = Some((prefix, mpi));
            }
        }
        if let Some((prefix, mpi)) = shortest_uninit_seen {
            self.report_use_of_moved_or_uninitialized(
                location,
                InitializationRequiringAction::PartialAssignment,
                (&prefix, base, range),
                mpi,
            );
            // While partial initialization is rejected, an attempt at it
            // does not make its `mut` unused.
            self.used_mut.insert(base.local);
        }
    }
}
