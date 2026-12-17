//! Qualifs, as rustc's `check_consts/qualifs.rs`: properties of a value
//! that keep it from being promoted, found from how it is computed (an
//! enum's variant without fields has none, whatever its type), and from
//! its type where that is all there is to go by (an argument, a call's
//! result).

use bluing_hir::hir::Container;
use bluing_ty::ty::{Ty, TyKind};

use super::{ConstCx, ConstQualifs};
use crate::mir::{
    AggregateKind, ConstDef, ConstantValue, Local, Operand, Place, PlaceElem, Rvalue,
};

pub trait Qualif {
    /// Whether moving out of a local takes the qualif away.
    const IS_CLEARED_ON_MOVE: bool;

    fn in_qualifs(qualifs: &ConstQualifs) -> bool;

    /// Whether any value of `ty` may have the qualif.
    fn in_any_value_of_ty(ccx: &mut ConstCx<'_, '_>, ty: Ty) -> bool;

    /// Whether a struct's or enum's value has the qualif only through its
    /// fields, so its fields' values decide.
    fn is_structural_in_adt_value() -> bool;
}

/// Memory that may be written through a shared reference.
pub struct HasMutInterior;

impl Qualif for HasMutInterior {
    const IS_CLEARED_ON_MOVE: bool = false;

    fn in_qualifs(qualifs: &ConstQualifs) -> bool {
        qualifs.has_mut_interior
    }

    fn in_any_value_of_ty(ccx: &mut ConstCx<'_, '_>, ty: Ty) -> bool {
        !ccx.env.is_freeze(ccx.cx, ccx.q, ty)
    }

    /// Only `UnsafeCell` (which `std` does not have yet) has interior
    /// mutability of its own.
    fn is_structural_in_adt_value() -> bool {
        true
    }
}

/// A value whose drop may run code: promoting it would never drop it.
pub struct NeedsDrop;

impl Qualif for NeedsDrop {
    const IS_CLEARED_ON_MOVE: bool = true;

    fn in_qualifs(qualifs: &ConstQualifs) -> bool {
        qualifs.needs_drop
    }

    fn in_any_value_of_ty(ccx: &mut ConstCx<'_, '_>, ty: Ty) -> bool {
        ccx.env.needs_drop(ccx.cx, ccx.q, ty)
    }

    /// Only a type with a destructor (`Drop` does not exist yet) needs
    /// dropping whatever its fields hold.
    fn is_structural_in_adt_value() -> bool {
        true
    }
}

/// How the qualifs of locals are found: by what was assigned to them, or
/// the state of a dataflow analysis.
pub type InLocal<'f> = dyn FnMut(&mut ConstCx<'_, '_>, Local) -> bool + 'f;

/// Whether `rvalue`'s value has qualif `Q`.
pub fn in_rvalue<Q: Qualif>(
    ccx: &mut ConstCx<'_, '_>,
    in_local: &mut InLocal<'_>,
    rvalue: &Rvalue,
) -> bool {
    match rvalue {
        Rvalue::Discriminant(place) | Rvalue::CopyForDeref(place) => {
            in_place::<Q>(ccx, in_local, place)
        }
        Rvalue::Use(operand, _)
        | Rvalue::Repeat(operand, _)
        | Rvalue::UnaryOp(_, operand)
        | Rvalue::Cast(_, operand, _) => in_operand::<Q>(ccx, in_local, operand),
        Rvalue::BinaryOp(_, operands) => {
            in_operand::<Q>(ccx, in_local, &operands.0)
                || in_operand::<Q>(ccx, in_local, &operands.1)
        }
        Rvalue::Ref(_, place) | Rvalue::RawPtr(_, place) => {
            // A reborrow is like a copy of the reference.
            if let Some((base, PlaceElem::Deref)) = place.iter_projections().next_back() {
                let base_ty = base.ty(&ccx.body.local_decls, &mut ccx.cx.interner).ty;
                if let TyKind::Ref(..) = ccx.cx.interner.kind(base_ty) {
                    return in_place::<Q>(ccx, in_local, &base);
                }
            }
            in_place::<Q>(ccx, in_local, place)
        }
        Rvalue::Aggregate(kind, operands) => {
            if let AggregateKind::Adt { adt, substs, .. } = **kind
                && !Q::is_structural_in_adt_value()
            {
                let ty = ccx.cx.interner.intern(TyKind::Adt(adt, substs));
                return Q::in_any_value_of_ty(ccx, ty);
            }
            operands
                .iter()
                .any(|operand| in_operand::<Q>(ccx, in_local, operand))
        }
    }
}

/// Whether the value in `place` has qualif `Q`: a part of a local has it
/// if the local does and the part's type may, and what a pointer points
/// to has it if its type may.
pub fn in_place<Q: Qualif>(
    ccx: &mut ConstCx<'_, '_>,
    in_local: &mut InLocal<'_>,
    place: &Place,
) -> bool {
    let mut place = place.clone();
    while let Some(elem) = place.projection.pop() {
        if let PlaceElem::Index(index) = elem
            && in_local(ccx, index)
        {
            return true;
        }
        let interner = &mut ccx.cx.interner;
        let base_ty = place.ty(&ccx.body.local_decls, interner);
        let projected = base_ty.projection_ty(&elem, interner).ty;
        if !Q::in_any_value_of_ty(ccx, projected) {
            return false;
        }
        // Nothing is known of what a pointer points to.
        if elem == PlaceElem::Deref {
            return true;
        }
    }
    in_local(ccx, place.local)
}

/// Whether `operand`'s value has qualif `Q`; a constant item's value has
/// what its body's analysis found (that of a trait's constant is not
/// looked into), if its type may.
pub fn in_operand<Q: Qualif>(
    ccx: &mut ConstCx<'_, '_>,
    in_local: &mut InLocal<'_>,
    operand: &Operand,
) -> bool {
    let constant = match operand {
        Operand::Copy(place) | Operand::Move(place) => {
            return in_place::<Q>(ccx, in_local, place);
        }
        Operand::Constant(constant) => constant,
    };
    if let ConstantValue::Unevaluated { def, .. } = constant.value
        && !matches!(def, ConstDef::Item(id) if matches!(ccx.cx.hir.consts[id].container, Container::Trait(_)))
    {
        let qualifs = ccx.q.body_qualifs(ccx.cx, def.owner());
        if !Q::in_qualifs(&qualifs) {
            return false;
        }
    }
    Q::in_any_value_of_ty(ccx, constant.ty)
}
