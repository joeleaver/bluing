//! The parts a type is made of, for visitors that walk types.

use crate::ty::{GenericArg, Interner, Ty, TyKind};

/// The types, lifetimes and constants directly in `ty`, in order. A
/// function pointer's are inside its binder: visitors that count binders
/// handle it themselves.
pub fn children(interner: &Interner, ty: Ty) -> Vec<GenericArg> {
    match interner.kind(ty) {
        TyKind::Bool
        | TyKind::Char
        | TyKind::Str
        | TyKind::Never
        | TyKind::Int(_)
        | TyKind::Uint(_)
        | TyKind::Float(_)
        | TyKind::Param(_)
        | TyKind::Infer(_)
        | TyKind::Error => Vec::new(),
        TyKind::Adt(_, substs) | TyKind::FnDef(_, substs) => interner.args(*substs).to_vec(),
        TyKind::Alias(alias) => interner.args(alias.substs).to_vec(),
        TyKind::Ref(region, inner, _) => vec![GenericArg::Region(*region), GenericArg::Ty(*inner)],
        TyKind::RawPtr(inner, _) | TyKind::Slice(inner) => vec![GenericArg::Ty(*inner)],
        TyKind::Array(elem, len) => vec![GenericArg::Ty(*elem), GenericArg::Const(*len)],
        TyKind::Tuple(list) => interner
            .tys(*list)
            .iter()
            .map(|&ty| GenericArg::Ty(ty))
            .collect(),
        TyKind::FnPtr(sig) => (interner.tys(sig.inputs_and_output).iter())
            .map(|&ty| GenericArg::Ty(ty))
            .collect(),
    }
}
