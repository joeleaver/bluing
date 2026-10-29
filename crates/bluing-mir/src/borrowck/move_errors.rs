//! Moves out of what cannot be moved out of, as rustc's
//! `check_movable_place` and `diagnostics/move_errors.rs`: out of a
//! reference or raw pointer (E0507), out of an array or slice by index
//! (E0508); out of a type with a destructor (E0509) waits for `Drop`
//! (milestone 6). The moves a pattern makes are grouped, so that one
//! `let` or `match` arm gives one error.

use bluing_base::{Code, Diagnostic, TextRange};
use bluing_hir::hir::Container;
use bluing_ty::ty::{CallableId, Ty, TyKind};

use super::MirBorrowckCtxt;
use super::diagnostics::DescribePlaceOpt;
use crate::dataflow::move_paths::{InitLocation, LookupResult, MovePathIndex};
use crate::mir::{
    BindingForm, CallSource, LocalInfo, Location, Operand, Place, PlaceElem, PlaceTy, Rvalue,
    StatementKind, TerminatorKind,
};

#[derive(Clone, Debug)]
pub(super) enum IllegalMoveOriginKind {
    /// From behind a reference or pointer: `target_place` is what it
    /// points to (`*x` for a move out of `(*x).f`).
    BorrowedContent { target_place: Place },
    /// Out of an array or slice, by index or (out of a slice) by pattern.
    InteriorOfSliceOrArray { ty: Ty, is_index: bool },
}

#[derive(Clone, Debug)]
pub(super) struct MoveError {
    place: Place,
    location: Location,
    kind: IllegalMoveOriginKind,
}

/// Move errors grouped by what the user wrote.
enum GroupedMoveError {
    /// The place a pattern matches cannot be moved out of
    /// (`match x[0] { s => () }` with `x: &[String]`).
    MovesFromPlace {
        original_path: Place,
        range: TextRange,
        kind: IllegalMoveOriginKind,
    },
    /// Part of the value a pattern matches cannot be
    /// (`match &String::new() { &x => () }`).
    MovesFromValue {
        original_path: Place,
        range: TextRange,
        move_from: MovePathIndex,
        kind: IllegalMoveOriginKind,
    },
    /// Everything not from a pattern.
    OtherIllegalMove {
        original_path: Place,
        range: TextRange,
        kind: IllegalMoveOriginKind,
    },
}

/// Where the reference or pointer a moved place is behind comes from.
pub(super) enum BorrowedContentSource {
    DerefRawPointer,
    DerefMutableRef,
    DerefSharedRef,
    OverloadedDeref(Ty),
    OverloadedIndex(Ty),
}

impl MirBorrowckCtxt<'_, '_> {
    /// Records an error if `place` cannot be moved out of: the first
    /// projection that makes it so decides.
    pub(super) fn check_movable_place(&mut self, location: Location, place: &Place) {
        let mut place_ty = PlaceTy::from_ty(self.body.local(place.local).ty);
        for (base, elem) in place.iter_projections() {
            let kind = self.cx.interner.kind(place_ty.ty).clone();
            let error = match elem {
                PlaceElem::Deref => match kind {
                    // No `Box` yet, which owns what it points to.
                    TyKind::Ref(..) | TyKind::RawPtr(..) => {
                        Some(IllegalMoveOriginKind::BorrowedContent {
                            target_place: base.project(PlaceElem::Deref),
                        })
                    }
                    _ => unreachable!("a dereference of a reference or pointer"),
                },
                // A field of a type with a destructor (E0509) waits for
                // `Drop` (milestone 6).
                PlaceElem::Field(..) => None,
                PlaceElem::ConstantIndex { .. } | PlaceElem::Subslice { .. } => match kind {
                    TyKind::Slice(_) => Some(IllegalMoveOriginKind::InteriorOfSliceOrArray {
                        ty: place_ty.ty,
                        is_index: false,
                    }),
                    TyKind::Array(..) => None,
                    _ => unreachable!("a slice pattern of an array or slice"),
                },
                PlaceElem::Index(_) => Some(IllegalMoveOriginKind::InteriorOfSliceOrArray {
                    ty: place_ty.ty,
                    is_index: true,
                }),
                PlaceElem::Downcast(_) => None,
            };
            if let Some(kind) = error {
                self.move_errors.push(MoveError {
                    place: place.clone(),
                    location,
                    kind,
                });
                return;
            }
            place_ty = place_ty.projection_ty(elem, &mut self.cx.interner);
        }
    }

    pub(super) fn report_move_errors(&mut self) {
        let mut grouped = Vec::new();
        for error in std::mem::take(&mut self.move_errors) {
            self.append_to_grouped_errors(&mut grouped, error);
        }
        for error in grouped {
            self.report(error);
        }
    }

    fn append_to_grouped_errors(&self, grouped: &mut Vec<GroupedMoveError>, error: MoveError) {
        let MoveError {
            place: original_path,
            location,
            kind,
        } = error;
        // A place that is not a temporary is assigned only where a user
        // variable is initialized.
        let block = self.body.block(location.block);
        if let Some(statement) = block.statements.get(location.statement_index)
            && let StatementKind::Assign(place, Rvalue::Use(Operand::Move(move_from), _)) =
                &statement.kind
            && let Some(local) = place.as_local()
            && let LocalInfo::User {
                form:
                    BindingForm::Var {
                        opt_match_place: Some((match_place, match_range)),
                    },
                ..
            } = &self.body.local(local).info
        {
            self.append_binding_error(
                grouped,
                kind,
                original_path,
                move_from,
                match_place.as_ref(),
                *match_range,
                statement.source_info.range,
            );
            return;
        }
        grouped.push(GroupedMoveError::OtherIllegalMove {
            original_path,
            range: self.body.source_info(location).range,
            kind,
        });
    }

    #[allow(clippy::too_many_arguments)]
    fn append_binding_error(
        &self,
        grouped: &mut Vec<GroupedMoveError>,
        kind: IllegalMoveOriginKind,
        original_path: Place,
        move_from: &Place,
        match_place: Option<&Place>,
        match_range: TextRange,
        statement_range: TextRange,
    ) {
        let from_simple_let = match_place.is_none();
        let match_place = match_place.unwrap_or(move_from);
        match self.move_data.rev_lookup.find(match_place) {
            // The error is with the place matched.
            LookupResult::Parent(_) => {
                for error in grouped.iter() {
                    if let GroupedMoveError::MovesFromPlace { range, .. } = error
                        && *range == match_range
                    {
                        return;
                    }
                }
                // No need to point at `x` in `let x = ...`.
                let range = if from_simple_let {
                    statement_range
                } else {
                    match_range
                };
                grouped.push(GroupedMoveError::MovesFromPlace {
                    original_path,
                    range,
                    kind,
                });
            }
            // The error is with the pattern.
            LookupResult::Exact(_) => {
                let LookupResult::Parent(Some(mpi)) = self.move_data.rev_lookup.find(move_from)
                else {
                    unreachable!("what a binding moves from projects the place matched");
                };
                for error in grouped.iter() {
                    if let GroupedMoveError::MovesFromValue {
                        range, move_from, ..
                    } = error
                        && *range == match_range
                        && *move_from == mpi
                    {
                        return;
                    }
                }
                grouped.push(GroupedMoveError::MovesFromValue {
                    original_path,
                    range: match_range,
                    move_from: mpi,
                    kind,
                });
            }
        }
    }

    fn report(&mut self, error: GroupedMoveError) {
        // rustc skips a type whose `Copy` impl is incoherent; such a crate
        // has errors, and is not borrow checked.
        let (range, original_path, kind) = match error {
            GroupedMoveError::MovesFromPlace {
                range,
                original_path,
                kind,
            }
            | GroupedMoveError::MovesFromValue {
                range,
                original_path,
                kind,
                ..
            }
            | GroupedMoveError::OtherIllegalMove {
                range,
                original_path,
                kind,
            } => (range, original_path, kind),
        };
        let message = match kind {
            IllegalMoveOriginKind::BorrowedContent { target_place } => {
                self.cannot_move_from_borrowed_content(&original_path, &target_place)
            }
            IllegalMoveOriginKind::InteriorOfSliceOrArray { ty, is_index } => {
                self.cannot_move_out_of_interior_noncopy(ty, Some(is_index))
            }
        };
        let diagnostic = Diagnostic::new(self.file, range, Code::MoveOut, message);
        self.diags.buffer_error(diagnostic);
    }

    fn cannot_move_from_borrowed_content(
        &mut self,
        move_place: &Place,
        target_place: &Place,
    ) -> String {
        let ty = target_place
            .ty(&self.body.local_decls, &mut self.cx.interner)
            .ty;
        let Some((PlaceElem::Deref, base_projection)) = target_place.projection.split_last() else {
            unreachable!("the target of a move from borrowed content is a dereference");
        };
        let deref_base = Place {
            local: target_place.local,
            projection: base_projection.to_vec(),
        };
        if deref_base.projection.is_empty() {
            let local = deref_base.local;
            match self.body.local(local).info.clone() {
                LocalInfo::RefForGuard(_) => {
                    let name = self.local_names[local.index()]
                        .as_ref()
                        .map_or("the place".to_owned(), |name| format!("`{name}`"));
                    return format!("cannot move out of {name} in pattern guard");
                }
                LocalInfo::StaticRef(_) => {
                    let description = if move_place.projection.len() == 1 {
                        format!("static item {}", self.describe_any_place(move_place))
                    } else {
                        let base_static = Place {
                            local,
                            projection: vec![PlaceElem::Deref],
                        };
                        format!(
                            "{} as {} is a static item",
                            self.describe_any_place(move_place),
                            self.describe_any_place(&base_static)
                        )
                    };
                    return format!("cannot move out of {description}");
                }
                _ => {}
            }
        }
        if let TyKind::Array(..) | TyKind::Slice(_) = self.cx.interner.kind(ty) {
            return self.cannot_move_out_of_interior_noncopy(ty, None);
        }
        let source = self.borrowed_content_source(&deref_base);
        let place_desc = self.describe_place_with_options(
            move_place,
            DescribePlaceOpt {
                including_downcast: false,
                including_tuple_field: false,
            },
        );
        let name = self.describe_name(move_place);
        let description = match (place_desc, name, source.describe_for_named_place()) {
            (Some(place), Some(name), Some(source)) => {
                format!("`{place}` as enum variant `{name}` which is behind a {source}")
            }
            (Some(place), Some(name), None) => format!("`{place}` as enum variant `{name}`"),
            (Some(place), _, Some(source)) => format!("`{place}` which is behind a {source}"),
            _ => self.describe_for_unnamed_place(&source),
        };
        format!("cannot move out of {description}")
    }

    fn cannot_move_out_of_interior_noncopy(&self, ty: Ty, is_index: Option<bool>) -> String {
        let type_name = match (self.cx.interner.kind(ty), is_index) {
            (TyKind::Array(..), Some(true) | None) => "array",
            (TyKind::Slice(_), _) => "slice",
            _ => unreachable!("only arrays by index and slices cannot be moved out of"),
        };
        format!(
            "cannot move out of type `{}`, a non-copy {type_name}",
            self.cx.display(ty, Some(self.env.generics()))
        )
    }

    /// Whether `deref_base`, which a moved place dereferences, is the
    /// result of an overloaded dereference or index, or else what kind of
    /// pointer it is.
    pub(super) fn borrowed_content_source(&mut self, deref_base: &Place) -> BorrowedContentSource {
        if let LookupResult::Exact(mpi) | LookupResult::Parent(Some(mpi)) =
            self.move_data.rev_lookup.find(deref_base)
        {
            for &init in &self.move_data.init_path_map[mpi.index()] {
                let InitLocation::Statement(location) = self.move_data.inits[init.index()].location
                else {
                    continue;
                };
                let block = self.body.block(location.block);
                if location.statement_index != block.statements.len() {
                    continue;
                }
                if let TerminatorKind::Call {
                    func,
                    source: CallSource::OverloadedOperator,
                    ..
                } = &block.terminator().kind
                    && let Some(source) = self.source_from_call(func)
                {
                    return source;
                }
            }
        }
        let base_ty = deref_base
            .ty(&self.body.local_decls, &mut self.cx.interner)
            .ty;
        match self.cx.interner.kind(base_ty) {
            TyKind::RawPtr(..) => BorrowedContentSource::DerefRawPointer,
            TyKind::Ref(_, _, bluing_ty::ty::Mutability::Mut) => {
                BorrowedContentSource::DerefMutableRef
            }
            TyKind::Ref(..) => BorrowedContentSource::DerefSharedRef,
            // An overloaded dereference whose call was not found.
            _ => BorrowedContentSource::OverloadedDeref(base_ty),
        }
    }

    /// The source a call of `Deref::deref`, `DerefMut::deref_mut`,
    /// `Index::index` or `IndexMut::index_mut` gives.
    fn source_from_call(&mut self, func: &Operand) -> Option<BorrowedContentSource> {
        let ty = func.ty(&self.body.local_decls, &mut self.cx.interner);
        let TyKind::FnDef(CallableId::Fn(id), substs) = *self.cx.interner.kind(ty) else {
            return None;
        };
        let Container::Trait(trait_id) = self.cx.hir.functions[id].container else {
            return None;
        };
        let is = |cx: &bluing_ty::TyCx<'_>, lang: &str| cx.lang_trait(lang) == Some(trait_id);
        let self_ty = || match self.cx.interner.args(substs)[0] {
            bluing_ty::ty::GenericArg::Ty(ty) => ty,
            _ => unreachable!("`Self` is a type"),
        };
        if is(self.cx, "deref") || is(self.cx, "deref_mut") {
            Some(BorrowedContentSource::OverloadedDeref(self_ty()))
        } else if is(self.cx, "index") || is(self.cx, "index_mut") {
            Some(BorrowedContentSource::OverloadedIndex(self_ty()))
        } else {
            None
        }
    }

    /// What makes a place immutable, for a mutability error.
    pub(super) fn describe_for_immutable_place(&self, source: &BorrowedContentSource) -> String {
        let generics = Some(self.env.generics());
        match source {
            BorrowedContentSource::DerefRawPointer => "a `*const` pointer".to_owned(),
            BorrowedContentSource::DerefSharedRef => "a `&` reference".to_owned(),
            BorrowedContentSource::DerefMutableRef => {
                unreachable!("a mutable reference makes nothing immutable")
            }
            BorrowedContentSource::OverloadedDeref(ty) => {
                format!("dereference of `{}`", self.cx.display(*ty, generics))
            }
            BorrowedContentSource::OverloadedIndex(ty) => {
                format!("an index of `{}`", self.cx.display(*ty, generics))
            }
        }
    }

    fn describe_for_unnamed_place(&self, source: &BorrowedContentSource) -> String {
        let generics = Some(self.env.generics());
        match source {
            BorrowedContentSource::DerefRawPointer => "a raw pointer".to_owned(),
            BorrowedContentSource::DerefSharedRef => "a shared reference".to_owned(),
            BorrowedContentSource::DerefMutableRef => "a mutable reference".to_owned(),
            // `Rc` and `Arc` wait for milestone 6.
            BorrowedContentSource::OverloadedDeref(ty) => {
                format!("dereference of `{}`", self.cx.display(*ty, generics))
            }
            BorrowedContentSource::OverloadedIndex(ty) => {
                format!("index of `{}`", self.cx.display(*ty, generics))
            }
        }
    }
}

impl BorrowedContentSource {
    fn describe_for_named_place(&self) -> Option<&'static str> {
        match self {
            BorrowedContentSource::DerefRawPointer => Some("raw pointer"),
            BorrowedContentSource::DerefSharedRef => Some("shared reference"),
            BorrowedContentSource::DerefMutableRef => Some("mutable reference"),
            BorrowedContentSource::OverloadedDeref(_)
            | BorrowedContentSource::OverloadedIndex(_) => None,
        }
    }
}
