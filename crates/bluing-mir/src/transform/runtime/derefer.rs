//! `Derefer` and `EraseDerefTemps`, as rustc's: a place that dereferences
//! a pointer it reaches through a projection (`(*(_1.0)).1`) reads that
//! pointer into a deref temporary first (`_5 = deref_copy (_1.0)`, then
//! `(*_5).1`), so each place dereferences at most its local. Drop
//! elaboration's move paths see through the deref temporaries; then they
//! become ordinary copies into ordinary temporaries.

use crate::mir::visit::{places_in_statement_mut, places_in_terminator_mut};
use crate::mir::{
    Body, LocalInfo, Location, Operand, Place, PlaceElem, Rvalue, StatementKind, WithRetag,
};
use crate::transform::patch::MirPatch;
use bluing_ty::ty::Interner;

pub fn derefer(body: &mut Body, interner: &mut Interner) {
    let mut patch = MirPatch::new(body);
    let local_decls = body.local_decls.clone();
    for (block_index, block) in body.basic_blocks.iter_mut().enumerate() {
        let block_id = crate::mir::BasicBlock(block_index as u32);
        let count = block.statements.len();
        for (index, statement) in block.statements.iter_mut().enumerate() {
            let location = Location {
                block: block_id,
                statement_index: index,
            };
            places_in_statement_mut(&mut statement.kind, &mut |place| {
                separate_derefs(place, location, &local_decls, &mut patch, interner);
            });
        }
        let location = Location {
            block: block_id,
            statement_index: count,
        };
        let terminator = block
            .terminator
            .as_mut()
            .expect("every block is terminated");
        places_in_terminator_mut(&mut terminator.kind, &mut |place| {
            separate_derefs(place, location, &local_decls, &mut patch, interner);
        });
    }
    patch.apply(body);
}

/// Reads each pointer `place` dereferences after its first projection into
/// a deref temporary, before `location`, and makes `place` go through the
/// last.
fn separate_derefs(
    place: &mut Place,
    location: Location,
    local_decls: &[crate::mir::LocalDecl],
    patch: &mut MirPatch,
    interner: &mut Interner,
) {
    if place.projection.len() < 2 || !place.projection[1..].contains(&PlaceElem::Deref) {
        return;
    }
    let last_deref = (place.projection.iter())
        .rposition(|elem| *elem == PlaceElem::Deref)
        .expect("a dereference");
    let mut base_local = place.local;
    let mut done = 0;
    let projections: Vec<(Place, PlaceElem)> = place
        .iter_projections()
        .map(|(prefix, elem)| (prefix, elem.clone()))
        .collect();
    for (index, (prefix, elem)) in projections.into_iter().enumerate() {
        if prefix.projection.is_empty() || elem != PlaceElem::Deref {
            continue;
        }
        let ty = prefix.ty(local_decls, interner).ty;
        let range = local_decls[prefix.local.index()].source_info.range;
        let temp = patch.new_local_with_info(ty, range, LocalInfo::DerefTemp);
        let deref_place = Place {
            local: base_local,
            projection: prefix.projection[done..].to_vec(),
        };
        patch.add_assign(
            location,
            Place::local(temp),
            Rvalue::CopyForDeref(deref_place),
        );
        base_local = temp;
        done = prefix.projection.len();
        if index == last_deref {
            *place = Place {
                local: temp,
                projection: place.projection[index..].to_vec(),
            };
        }
    }
}

/// Deref temporaries become ordinary temporaries, read by ordinary
/// copies.
pub fn erase_deref_temps(body: &mut Body) {
    for block in &mut body.basic_blocks {
        for statement in &mut block.statements {
            if let StatementKind::Assign(_, rvalue @ Rvalue::CopyForDeref(_)) = &mut statement.kind
            {
                let Rvalue::CopyForDeref(place) = rvalue else {
                    unreachable!("matched")
                };
                *rvalue = Rvalue::Use(Operand::Copy(place.clone()), WithRetag::No);
            }
        }
    }
    for decl in &mut body.local_decls {
        if decl.info == LocalInfo::DerefTemp {
            decl.info = LocalInfo::Temp;
        }
    }
}
