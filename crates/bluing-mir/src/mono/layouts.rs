//! Types too big for wasm32, reported where rustc's code generation lays
//! out what it compiles: for each collected function instance, the
//! argument and return types of its ABI (at the function), then each
//! local (at its declaration), then each place its blocks that run
//! project through (rustc gives those no place; Bluing gives the
//! statement's). The error is fatal in rustc: only the first is reported.
//! Which instance comes first follows the collected items' order, where
//! rustc's follows its codegen units.

use bluing_base::{Code, Diagnostic, FileId, TextRange};
use bluing_hir::BodyOwner;
use bluing_ty::layout::LayoutError;
use bluing_ty::ty::{CallableId, Ty};

use super::collector::{MonoItem, MonoItems};
use super::instance::{self, Instance, InstanceDef};
use super::mentioned::mono_reachable;
use crate::interpret::Evaluator;
use crate::mir::visit::{PlaceContext, Visitor};
use crate::mir::{Body, Location, Place, PlaceTy};

/// The first type too big for wasm32 that compiling `mono`'s instances
/// lays out.
pub fn check_layouts(ev: &mut Evaluator<'_, '_>, mono: &MonoItems) -> Option<Diagnostic> {
    for &item in &mono.items {
        let MonoItem::Fn(instance) = item else {
            // A static's value was laid out when it was evaluated.
            continue;
        };
        if let Some(diagnostic) = check_instance(ev, mono, instance) {
            return Some(diagnostic);
        }
    }
    None
}

fn check_instance(
    ev: &mut Evaluator<'_, '_>,
    mono: &MonoItems,
    instance: Instance,
) -> Option<Diagnostic> {
    let substs = instance.substs;
    // The ABI: the return type, then the arguments (rustc's
    // `fn_abi_of_instance`), at the function.
    let (file, range) = def_loc(ev, instance);
    let (inputs, output) = match instance.def {
        InstanceDef::Item(callable) => {
            let (inputs, output) = ev.env.callable_sig(ev.cx, ev.q, callable, substs);
            (inputs, output)
        }
        InstanceDef::CloneShim(..) => {
            let body = &mono.shims[&shim_ty(instance)];
            let decls = &body.local_decls;
            (vec![decls[1].ty], decls[0].ty)
        }
        InstanceDef::Intrinsic(_) => return None,
    };
    for ty in std::iter::once(output).chain(inputs) {
        let ty = instance::monomorphize(ev, ty, substs);
        if let Some(diagnostic) = too_big(ev, ty, file, range) {
            return Some(diagnostic);
        }
    }
    let body = match instance.def {
        InstanceDef::Item(CallableId::Fn(id)) => ev
            .runtime_mir(BodyOwner::Fn(id))
            .expect("collected functions have MIR")
            .body
            .clone(),
        InstanceDef::CloneShim(..) => mono.shims[&shim_ty(instance)].clone(),
        // A constructor's body only builds its value from the arguments.
        InstanceDef::Item(_) | InstanceDef::Intrinsic(_) => return None,
    };
    let file = crate::check_consts::owner_loc(ev.cx, body.owner).0;
    // Each local, at its declaration.
    for decl in &body.local_decls {
        let ty = instance::monomorphize(ev, decl.ty, substs);
        if let Some(diagnostic) = too_big(ev, ty, file, decl.source_info.range) {
            return Some(diagnostic);
        }
    }
    // Each place the code projects through, in the blocks that run.
    let mut places = Places {
        body: &body,
        found: Vec::new(),
    };
    for block in mono_reachable(ev, &body, substs) {
        places.visit_basic_block(block, body.block(block));
    }
    for (place, range) in places.found {
        let mut place_ty = PlaceTy::from_ty(body.local(place.local).ty);
        for elem in &place.projection {
            place_ty = place_ty.projection_ty(elem, &mut ev.cx.interner);
            let ty = instance::monomorphize(ev, place_ty.ty, substs);
            if let Some(diagnostic) = too_big(ev, ty, file, range) {
                return Some(diagnostic);
            }
        }
    }
    None
}

/// The error for `ty` if it is too big for wasm32.
fn too_big(
    ev: &mut Evaluator<'_, '_>,
    ty: Ty,
    file: FileId,
    range: TextRange,
) -> Option<Diagnostic> {
    match ev.env.layout_of(ev.cx, ev.q, ty) {
        Err(LayoutError::SizeOverflow(ty)) => Some(Diagnostic::new(
            file,
            range,
            Code::TooBig,
            format!(
                "values of the type `{}` are too big for the target architecture",
                ev.cx.display(ty, None)
            ),
        )),
        Ok(_) => None,
        Err(other) => unreachable!("a monomorphic type's layout fails: {other:?}"),
    }
}

fn shim_ty(instance: Instance) -> Ty {
    match instance.def {
        InstanceDef::CloneShim(_, ty) => ty,
        _ => unreachable!("not a clone shim"),
    }
}

/// Where the instance's definition is.
fn def_loc(ev: &Evaluator<'_, '_>, instance: Instance) -> (FileId, TextRange) {
    let hir = ev.cx.hir;
    let loc = match instance.def {
        InstanceDef::Item(CallableId::Fn(id))
        | InstanceDef::CloneShim(id, _)
        | InstanceDef::Intrinsic(id) => hir.functions[id].loc,
        InstanceDef::Item(CallableId::StructCtor(id)) => hir.structs[id].loc,
        InstanceDef::Item(CallableId::VariantCtor(id)) => hir.variants[id].loc,
    };
    (loc.file, loc.range)
}

/// The places with projections a body's statements and terminators use,
/// with where.
struct Places<'b> {
    body: &'b Body,
    found: Vec<(Place, TextRange)>,
}

impl Visitor for Places<'_> {
    fn visit_place(&mut self, place: &Place, context: PlaceContext, location: Location) {
        if !place.projection.is_empty() {
            let block = self.body.block(location.block);
            let range = match block.statements.get(location.statement_index) {
                Some(statement) => statement.source_info.range,
                None => block.terminator().source_info.range,
            };
            self.found.push((place.clone(), range));
        }
        self.super_place(place, context, location);
    }
}
