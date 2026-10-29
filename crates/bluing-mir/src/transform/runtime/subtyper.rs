//! rustc's `Subtyper` (`add_subtyping_projections.rs`): where an
//! assignment's value is of a subtype of its place's type (by a
//! higher-ranked function pointer: `for<'a> fn(&'a u8)` stored as
//! `fn(&u8)`), the value goes to a temporary first and is cast to the
//! place's type (`Subtype`), so that runtime MIR relates types by equality.

use bluing_ty::fold::erase_regions;
use bluing_ty::ty::Interner;

use crate::mir::{Body, CastKind, LocalInfo, Location, Operand, Place, Rvalue, StatementKind};
use crate::transform::patch::MirPatch;

pub fn subtyper(body: &mut Body, interner: &mut Interner) {
    let mut patch = MirPatch::new(body);
    let local_decls = body.local_decls.clone();
    for (block_index, block) in body.basic_blocks.iter_mut().enumerate() {
        for (index, statement) in block.statements.iter_mut().enumerate() {
            let StatementKind::Assign(place, rvalue) = &mut statement.kind else {
                continue;
            };
            // Deref temporaries are not the code's, only desugaring's.
            if local_decls[place.local.index()].info == LocalInfo::DerefTemp {
                continue;
            }
            let place_ty = place.ty(&local_decls, interner).ty;
            let rvalue_ty = rvalue.ty(&local_decls, interner);
            // Function pointer types' bound lifetimes are anonymous already.
            let place_ty = erase_regions(interner, place_ty);
            let rvalue_ty = erase_regions(interner, rvalue_ty);
            if place_ty == rvalue_ty {
                continue;
            }
            let range = local_decls[place.local.index()].source_info.range;
            let temp = patch.new_temp(rvalue_ty, range);
            let location = Location {
                block: crate::mir::BasicBlock(block_index as u32),
                statement_index: index,
            };
            let value = std::mem::replace(
                rvalue,
                Rvalue::Cast(
                    CastKind::Subtype,
                    Operand::Move(Place::local(temp)),
                    place_ty,
                ),
            );
            patch.add_assign(location, Place::local(temp), value);
        }
    }
    patch.apply(body);
}
