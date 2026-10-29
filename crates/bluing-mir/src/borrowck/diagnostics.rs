//! What borrow checking's errors say, and how they are buffered, as
//! rustc's `diagnostics/mod.rs`: places are described as the code would
//! write them (`x.f`, `*r`, `a[..]`); errors are kept until the visit
//! ends, a use of moved values keyed by the moves, so that a later error
//! for the same moves replaces an earlier one.

use bluing_base::Diagnostic;
use bluing_hir::hir::Fields;
use bluing_ty::ty::{AdtId, TyKind};

use super::MirBorrowckCtxt;
use crate::dataflow::move_paths::MoveOutIndex;
use crate::mir::{Local, LocalInfo, Place, PlaceElem, PlaceTy};

#[derive(Default)]
pub(super) struct DiagnosticsBuffer {
    /// The uses of moved values, by the moves that reach them, with the
    /// place used, in the order the moves were first reported.
    buffered_move_errors: Vec<(Vec<MoveOutIndex>, Place, Diagnostic)>,
    buffered_diags: Vec<Diagnostic>,
}

impl DiagnosticsBuffer {
    pub(super) fn buffer_error(&mut self, diagnostic: Diagnostic) {
        self.buffered_diags.push(diagnostic);
    }

    /// Buffers the error for a use of the values `move_out_indices` moved,
    /// replacing an error for the same moves.
    pub(super) fn buffer_move_error(
        &mut self,
        move_out_indices: Vec<MoveOutIndex>,
        place: Place,
        diagnostic: Diagnostic,
    ) {
        match (self.buffered_move_errors.iter_mut()).find(|(moves, ..)| *moves == move_out_indices)
        {
            Some(entry) => *entry = (move_out_indices, place, diagnostic),
            None => (self.buffered_move_errors).push((move_out_indices, place, diagnostic)),
        }
    }

    /// The place of the error already buffered for these moves, if any.
    pub(super) fn has_move_error(&self, move_out_indices: &[MoveOutIndex]) -> Option<&Place> {
        (self.buffered_move_errors.iter())
            .find(|(moves, ..)| moves == move_out_indices)
            .map(|(_, place, _)| place)
    }

    /// Every error, by position (rustc sorts them by span).
    fn emit(mut self) -> Vec<Diagnostic> {
        let moves = std::mem::take(&mut self.buffered_move_errors);
        (self.buffered_diags).extend(moves.into_iter().map(|(.., diagnostic)| diagnostic));
        let mut diagnostics = self.buffered_diags;
        diagnostics.sort_by_key(|d| (d.range.start(), d.range.end()));
        diagnostics
    }
}

impl MirBorrowckCtxt<'_, '_> {
    pub(super) fn emit_errors(self) -> Vec<Diagnostic> {
        self.diags.emit()
    }

    /// `place` as the code would write it, if it can be: through a local
    /// the code names, without a variant (rustc's
    /// `describe_place_with_options`, including downcasts and tuple
    /// fields).
    pub(super) fn describe_place(&mut self, place: &Place) -> Option<String> {
        let local = place.local;
        let mut autoderef_index = None;
        let mut buf = String::new();
        let mut ok = self.append_local_to_string(local, &mut buf);
        for (index, elem) in place.projection.iter().enumerate() {
            match elem {
                PlaceElem::Deref => {
                    if index == 0 {
                        // The binding a guard reads through its reference.
                        if let LocalInfo::RefForGuard(_) = self.body.local(local).info {
                            continue;
                        }
                        if let LocalInfo::StaticRef(id) = self.body.local(local).info {
                            buf.push_str(&self.cx.hir.statics[id].name.to_string());
                            ok = true;
                            continue;
                        }
                    }
                    // Dereferences after the last field or index are
                    // written, the others automatic.
                    let autoderef_index = *autoderef_index.get_or_insert_with(|| {
                        (place.projection.iter())
                            .rposition(|elem| {
                                !matches!(elem, PlaceElem::Deref | PlaceElem::Downcast(_))
                            })
                            .map_or(0, |index| index + 1)
                    });
                    if index >= autoderef_index {
                        buf.insert(0, '*');
                    }
                }
                PlaceElem::Downcast(_) => return None,
                PlaceElem::Field(field, _) => {
                    let base = Place {
                        local,
                        projection: place.projection[..index].to_vec(),
                    };
                    if let Some(name) = self.describe_field(&base, *field) {
                        buf.push('.');
                        buf.push_str(&name);
                    }
                }
                PlaceElem::Index(index) => {
                    buf.push('[');
                    if !self.append_local_to_string(*index, &mut buf) {
                        buf.push('_');
                    }
                    buf.push(']');
                }
                // A slice pattern's elements are not written as places.
                PlaceElem::ConstantIndex { .. } | PlaceElem::Subslice { .. } => {
                    buf.push_str("[..]");
                }
            }
        }
        ok.then_some(buf)
    }

    /// Appends the name of `local`, if the code names it; whether it does.
    fn append_local_to_string(&self, local: Local, buf: &mut String) -> bool {
        match &self.local_names[local.index()] {
            Some(name) => {
                buf.push_str(&name.to_string());
                true
            }
            None => false,
        }
    }

    /// The name of field `field` of `base`: a struct's field name, a tuple's
    /// index.
    fn describe_field(&mut self, base: &Place, field: usize) -> Option<String> {
        let ty = base.ty(&self.body.local_decls, &mut self.cx.interner);
        let PlaceTy { ty, variant } = ty;
        match self.cx.interner.kind(ty).clone() {
            TyKind::Adt(AdtId::Struct(id), _) => {
                Some(field_name(&self.cx.hir.structs[id].fields, field))
            }
            TyKind::Adt(AdtId::Enum(_), _) => {
                let variant = variant.expect("a field of an enum is a variant's");
                Some(field_name(&self.cx.hir.variants[variant].fields, field))
            }
            TyKind::Tuple(_) => Some(field.to_string()),
            // Fields are of structs, variants and tuples only.
            _ => None,
        }
    }
}

fn field_name(fields: &Fields, index: usize) -> String {
    match fields {
        Fields::Record(fields) | Fields::Tuple(fields) => fields[index].name.to_string(),
        Fields::Unit => unreachable!("a field of a unit struct"),
    }
}
