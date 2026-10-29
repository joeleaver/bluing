//! Whether what an access writes may be written, as rustc's
//! `check_access_permissions` and `is_mutable` decide it, and the errors
//! when it may not (`diagnostics/mutability_errors.rs`): assigning twice
//! to an immutable variable (E0384), assigning to (E0594) or borrowing
//! mutably (E0596) what is not mutable. Each mutation of a `mut` variable
//! also counts as a use of its `mut` (the `unused_mut` lint).

use bluing_base::{Code, Diagnostic, TextRange};
use bluing_ty::ty::{Mutability, TyKind};

use super::flow::BorrowckDomain;
use super::{LocalMutationIsAllowed, MirBorrowckCtxt, ReadOrWrite, WriteKind};
use crate::dataflow::move_paths::InitIndex;
use crate::mir::{BindingForm, BindingMode, ImplicitSelfKind, Local, LocalInfo, Place, PlaceElem};

/// The local whose mutability made a place mutable, and how (rustc's
/// `RootPlace`): whether the place is the local itself, and whether it
/// was mutable only because mutating the local was allowed.
pub(super) struct RootPlace {
    local: Local,
    is_local: bool,
    is_local_mutation_allowed: LocalMutationIsAllowed,
}

/// What an access that may not be made does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AccessKind {
    MutableBorrow,
    Mutate,
}

impl MirBorrowckCtxt<'_, '_> {
    /// Checks that `place` may be written as `kind` writes it; whether an
    /// error was reported.
    pub(super) fn check_access_permissions(
        &mut self,
        (place, range): (&Place, TextRange),
        kind: ReadOrWrite,
        is_local_mutation_allowed: LocalMutationIsAllowed,
        state: &BorrowckDomain,
    ) -> bool {
        let (error_access, the_place_err) = match kind {
            ReadOrWrite::Reservation(WriteKind::MutableBorrow)
            | ReadOrWrite::Write(WriteKind::MutableBorrow) => {
                match self.is_mutable(place, is_local_mutation_allowed) {
                    Ok(root_place) => {
                        self.add_used_mut(root_place, state);
                        return false;
                    }
                    Err(place_err) => (AccessKind::MutableBorrow, place_err),
                }
            }
            ReadOrWrite::Reservation(WriteKind::Mutate) | ReadOrWrite::Write(WriteKind::Mutate) => {
                match self.is_mutable(place, is_local_mutation_allowed) {
                    Ok(root_place) => {
                        self.add_used_mut(root_place, state);
                        return false;
                    }
                    Err(place_err) => (AccessKind::Mutate, place_err),
                }
            }
            // Moving out of, dropping or ending the storage of a place
            // writes it, but needs no permission: a place that could not
            // be written was not moved out of (a move error).
            ReadOrWrite::Reservation(
                WriteKind::Move | WriteKind::Replace | WriteKind::StorageDeadOrDrop,
            )
            | ReadOrWrite::Write(
                WriteKind::Move | WriteKind::Replace | WriteKind::StorageDeadOrDrop,
            )
            | ReadOrWrite::Read => return false,
        };
        // As long as Rust rejects partial initialization, a mutation of an
        // immutable local never initialized is its initialization.
        if self.is_local_ever_initialized(place.local, state).is_none() {
            return false;
        }
        if let (AccessKind::Mutate, Some(_)) = (error_access, place.as_local()) {
            // A mutation of an immutable variable itself is an assignment.
            self.report_illegal_reassignment((place, range));
        } else {
            self.report_mutability_error(place, range, &the_place_err, error_access);
        }
        true
    }

    /// An initialization of `local` that may have happened.
    fn is_local_ever_initialized(&self, local: Local, state: &BorrowckDomain) -> Option<InitIndex> {
        let mpi = self.move_data.rev_lookup.find_local(local)?;
        (self.move_data.init_path_map[mpi.index()].iter())
            .find(|&&init| state.ever_inits.contains(init))
            .copied()
    }

    /// Marks the `mut` of a local mutated that may have been initialized
    /// as used: the mutation may be a reassignment.
    pub(super) fn add_used_mut(&mut self, root_place: RootPlace, state: &BorrowckDomain) {
        // Only closures' captured variables are used through projections.
        if root_place.is_local
            && root_place.is_local_mutation_allowed != LocalMutationIsAllowed::Yes
            && self
                .is_local_ever_initialized(root_place.local, state)
                .is_some()
        {
            self.used_mut.insert(root_place.local);
        }
    }

    /// Whether `place` can be written or borrowed mutably: the local it is
    /// rooted in, or the place that makes it immutable.
    pub(super) fn is_mutable(
        &mut self,
        place: &Place,
        is_local_mutation_allowed: LocalMutationIsAllowed,
    ) -> Result<RootPlace, Place> {
        let root = |is_local_mutation_allowed| RootPlace {
            local: place.local,
            is_local: place.projection.is_empty(),
            is_local_mutation_allowed,
        };
        let Some((elem, base_projection)) = place.projection.split_last() else {
            return match (
                self.body.local(place.local).mutability,
                is_local_mutation_allowed,
            ) {
                (Mutability::Not, LocalMutationIsAllowed::Yes) => {
                    Ok(root(LocalMutationIsAllowed::Yes))
                }
                (Mutability::Not, LocalMutationIsAllowed::No) => Err(place.clone()),
                (Mutability::Mut, allowed) => Ok(root(allowed)),
            };
        };
        let base = Place {
            local: place.local,
            projection: base_projection.to_vec(),
        };
        match elem {
            PlaceElem::Deref => {
                let base_ty = base.ty(&self.body.local_decls, &mut self.cx.interner).ty;
                match *self.cx.interner.kind(base_ty) {
                    // Shared borrowed data is never mutable.
                    TyKind::Ref(_, _, Mutability::Not) => Err(place.clone()),
                    // Mutably borrowed data is, through a unique path to
                    // the `&mut`.
                    TyKind::Ref(_, _, Mutability::Mut) => {
                        self.is_mutable(&base, LocalMutationIsAllowed::Yes)
                    }
                    TyKind::RawPtr(_, Mutability::Not) => Err(place.clone()),
                    // Always, whatever the context: the code checks.
                    TyKind::RawPtr(_, Mutability::Mut) => Ok(root(is_local_mutation_allowed)),
                    // No `Box` yet.
                    _ => unreachable!("a dereference of a reference or pointer"),
                }
            }
            // Everything else is owned by its base, so mutable if it is.
            PlaceElem::Field(..)
            | PlaceElem::Index(_)
            | PlaceElem::ConstantIndex { .. }
            | PlaceElem::Subslice { .. }
            | PlaceElem::Downcast(_) => self.is_mutable(&base, is_local_mutation_allowed),
        }
    }

    /// E0384, at the assignment.
    fn report_illegal_reassignment(&mut self, (place, range): (&Place, TextRange)) {
        let local = place.local;
        let from_arg = (1..=self.body.arg_count).contains(&local.index());
        let description = self.describe_any_place(place);
        let message = if from_arg {
            "to immutable argument"
        } else {
            "twice to immutable variable"
        };
        let diagnostic = Diagnostic::new(
            self.file,
            range,
            Code::Mutability,
            format!("cannot assign {message} {description}"),
        );
        self.diags.buffer_error(diagnostic);
    }

    /// E0594 or E0596: `access_place` written or borrowed mutably where
    /// `the_place_err` is not mutable.
    fn report_mutability_error(
        &mut self,
        access_place: &Place,
        range: TextRange,
        the_place_err: &Place,
        error_access: AccessKind,
    ) {
        let access_place_desc = self.describe_any_place(access_place);
        let local = the_place_err.local;
        let (item_msg, reason) = match the_place_err.projection.as_slice() {
            [] => {
                let reason = if access_place.as_local().is_some() {
                    ", as it is not declared as mutable".to_owned()
                } else {
                    let name = self.local_names[local.index()]
                        .as_ref()
                        .expect("an immutable local is named");
                    format!(", as `{name}` is not declared as mutable")
                };
                (access_place_desc, reason)
            }
            [PlaceElem::Deref]
                if matches!(self.body.local(local).info, LocalInfo::RefForGuard(_)) =>
            {
                (
                    access_place_desc,
                    ", as it is immutable for the pattern guard".to_owned(),
                )
            }
            [PlaceElem::Deref] if let LocalInfo::StaticRef(id) = self.body.local(local).info => {
                if access_place.projection.len() == 1 {
                    (
                        format!("immutable static item {access_place_desc}"),
                        String::new(),
                    )
                } else {
                    let name = &self.cx.hir.statics[id].name;
                    (
                        access_place_desc,
                        format!(", as `{name}` is an immutable static item"),
                    )
                }
            }
            [base_projection @ .., PlaceElem::Deref] => {
                let base = Place {
                    local,
                    projection: base_projection.to_vec(),
                };
                let source = self.borrowed_content_source(&base);
                let pointer_type = self.describe_for_immutable_place(&source);
                match self.describe_place(access_place) {
                    Some(description) => {
                        let reason = match error_access {
                            AccessKind::Mutate => format!(", which is behind {pointer_type}"),
                            AccessKind::MutableBorrow => {
                                format!(", as it is behind {pointer_type}")
                            }
                        };
                        (format!("`{description}`"), reason)
                    }
                    None => (format!("data in {pointer_type}"), String::new()),
                }
            }
            // A field is immutable only as a closure's captured variable.
            _ => unreachable!("an immutable place is a local or a dereference"),
        };
        match error_access {
            AccessKind::Mutate => {
                let diagnostic = Diagnostic::new(
                    self.file,
                    range,
                    Code::Mutability,
                    format!("cannot assign to {item_msg}{reason}"),
                );
                self.diags.buffer_error(diagnostic);
            }
            AccessKind::MutableBorrow => {
                let message = format!("cannot borrow {item_msg} as mutable{reason}");
                let mut diagnostic = Diagnostic::new(self.file, range, Code::Mutability, message);
                // The errors for a variable that could be made mutable
                // are one, at its declaration once there are several.
                if the_place_err.projection.is_empty() && self.can_be_made_mutable(local) {
                    let declaration = self.body.local(local).source_info.range;
                    let count = match self.diags.get_buffered_mut_error(declaration) {
                        Some((buffered, count)) => {
                            diagnostic = buffered;
                            if count + 1 == 2 {
                                diagnostic.range = declaration;
                            }
                            count + 1
                        }
                        None => 1,
                    };
                    self.diags.buffer_mut_error(declaration, diagnostic, count);
                } else {
                    self.diags.buffer_error(diagnostic);
                }
            }
        }
    }

    /// Whether `local` is a variable bound by value, which `mut` would
    /// make mutable (rustc's `can_be_made_mutable`).
    fn can_be_made_mutable(&self, local: Local) -> bool {
        matches!(
            self.body.local(local).info,
            LocalInfo::User {
                mode: BindingMode::Move,
                form: BindingForm::Var { .. },
                ..
            } | LocalInfo::User {
                form: BindingForm::ImplicitSelf(ImplicitSelfKind::Imm),
                ..
            }
        )
    }
}
