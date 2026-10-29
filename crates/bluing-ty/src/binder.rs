//! Binders: a function's signature binds its late-bound and elided
//! lifetimes, a function pointer type its own ([`Region::Bound`]).
//! Instantiating a binder replaces what it binds (rustc's
//! `BoundVarReplacer`); liberating a signature in its function's body frees
//! them ([`Region::LateParam`]).

use crate::fold::{TyFolder, fold_sig, super_fold_ty};
use crate::ty::{
    BoundRegion, BoundRegionKind, DebruijnIndex, FnSig, Interner, Region, Ty, TyKind, TypeFlags,
};

/// Replaces the lifetimes the binder at `current` binds.
struct BoundVarReplacer<'a, 'f> {
    interner: &'a mut Interner,
    current: DebruijnIndex,
    replace: &'f mut dyn FnMut(&mut Interner, BoundRegion) -> Region,
}

impl TyFolder for BoundVarReplacer<'_, '_> {
    fn interner(&mut self) -> &mut Interner {
        self.interner
    }

    fn fold_ty(&mut self, ty: Ty) -> Ty {
        if !self.interner.flags(ty).intersects(TypeFlags::HAS_RE_BOUND) {
            return ty;
        }
        super_fold_ty(self, ty)
    }

    fn fold_region(&mut self, region: Region) -> Region {
        match region {
            // What replaces a bound lifetime is free: nothing to shift.
            Region::Bound(debruijn, bound) if debruijn == self.current => {
                (self.replace)(self.interner, bound)
            }
            _ => region,
        }
    }

    fn fold_binder_sig(&mut self, sig: FnSig) -> FnSig {
        self.current = self.current.shifted_in();
        let sig = fold_sig(self, sig);
        self.current = self.current.shifted_out();
        sig
    }
}

/// The types of a binder's contents (a signature's inputs and output) with
/// what it binds replaced by `replace`.
pub fn instantiate_bound_regions(
    interner: &mut Interner,
    tys: &[Ty],
    replace: &mut dyn FnMut(&mut Interner, BoundRegion) -> Region,
) -> Vec<Ty> {
    let mut folder = BoundVarReplacer {
        interner,
        current: DebruijnIndex::INNERMOST,
        replace,
    };
    tys.iter().map(|&ty| folder.fold_ty(ty)).collect()
}

/// A signature's contents instantiated by `replace`.
pub fn instantiate_sig(
    interner: &mut Interner,
    sig: FnSig,
    replace: &mut dyn FnMut(&mut Interner, BoundRegion) -> Region,
) -> FnSig {
    let mut folder = BoundVarReplacer {
        interner,
        current: DebruijnIndex::INNERMOST,
        replace,
    };
    fold_sig(&mut folder, sig)
}

/// A function's signature in its body: its late-bound and elided lifetimes
/// free (rustc's `liberate_late_bound_regions`).
pub fn liberate_sig(interner: &mut Interner, sig: FnSig) -> FnSig {
    instantiate_sig(interner, sig, &mut |_, bound| Region::LateParam(bound))
}

/// `ty` with every lifetime erased, those its function pointer types bind
/// too: what types that differ only by subtyping have in common.
pub fn erase_all_regions(interner: &mut Interner, ty: Ty) -> Ty {
    struct EraseAll<'a>(&'a mut Interner);
    impl TyFolder for EraseAll<'_> {
        fn interner(&mut self) -> &mut Interner {
            self.0
        }

        fn fold_ty(&mut self, ty: Ty) -> Ty {
            let flags = TypeFlags::HAS_FREE_REGIONS.union(TypeFlags::HAS_RE_BOUND);
            if !self.0.flags(ty).intersects(flags) {
                return ty;
            }
            super_fold_ty(self, ty)
        }

        fn fold_region(&mut self, _: Region) -> Region {
            Region::Erased
        }
    }
    EraseAll(interner).fold_ty(ty)
}

/// The lifetimes a binder whose contents are `tys` binds, by variable.
pub fn bound_vars(interner: &Interner, tys: &[Ty]) -> Vec<BoundRegion> {
    let mut found = Vec::new();
    for &ty in tys {
        collect_bound(interner, ty, DebruijnIndex::INNERMOST, &mut found);
    }
    found.sort_by_key(|bound: &BoundRegion| bound.var);
    found.dedup_by_key(|bound| bound.var);
    found
}

fn collect_bound(
    interner: &Interner,
    ty: Ty,
    current: DebruijnIndex,
    found: &mut Vec<BoundRegion>,
) {
    if !interner.flags(ty).intersects(TypeFlags::HAS_RE_BOUND) {
        return;
    }
    let region = |region: Region, found: &mut Vec<BoundRegion>| {
        if let Region::Bound(debruijn, bound) = region
            && debruijn == current
        {
            found.push(bound);
        }
    };
    match interner.kind(ty) {
        TyKind::Ref(r, inner, _) => {
            region(*r, found);
            collect_bound(interner, *inner, current, found);
        }
        TyKind::FnPtr(sig) => {
            for &ty in interner.tys(sig.inputs_and_output) {
                collect_bound(interner, ty, current.shifted_in(), found);
            }
        }
        _ => {
            for arg in crate::walk::children(interner, ty) {
                match arg {
                    crate::ty::GenericArg::Ty(ty) => collect_bound(interner, ty, current, found),
                    crate::ty::GenericArg::Region(r) => region(r, found),
                    crate::ty::GenericArg::Const(_) => {}
                }
            }
        }
    }
}

/// `sig` with its bound lifetimes renumbered in order of first appearance
/// and made anonymous (rustc's `anonymize_bound_vars`): the signature of a
/// function pointer type, whose equal types are then identical.
pub fn anonymize_sig(interner: &mut Interner, sig: FnSig) -> FnSig {
    let mut order: Vec<u32> = Vec::new();
    let tys = interner.tys(sig.inputs_and_output).to_vec();
    for &ty in &tys {
        first_appearances(interner, ty, DebruijnIndex::INNERMOST, &mut order);
    }
    instantiate_sig(interner, sig, &mut |_, bound| {
        let var = order.iter().position(|&v| v == bound.var).unwrap_or(0) as u32;
        Region::Bound(
            DebruijnIndex::INNERMOST,
            BoundRegion {
                var,
                kind: BoundRegionKind::Anon,
            },
        )
    })
}

fn first_appearances(interner: &Interner, ty: Ty, current: DebruijnIndex, order: &mut Vec<u32>) {
    if !interner.flags(ty).intersects(TypeFlags::HAS_RE_BOUND) {
        return;
    }
    let region = |region: Region, order: &mut Vec<u32>| {
        if let Region::Bound(debruijn, bound) = region
            && debruijn == current
            && !order.contains(&bound.var)
        {
            order.push(bound.var);
        }
    };
    match interner.kind(ty) {
        TyKind::Ref(r, inner, _) => {
            region(*r, order);
            first_appearances(interner, *inner, current, order);
        }
        TyKind::FnPtr(sig) => {
            for &ty in interner.tys(sig.inputs_and_output) {
                first_appearances(interner, ty, current.shifted_in(), order);
            }
        }
        _ => {
            for arg in crate::walk::children(interner, ty) {
                match arg {
                    crate::ty::GenericArg::Ty(ty) => {
                        first_appearances(interner, ty, current, order)
                    }
                    crate::ty::GenericArg::Region(r) => region(r, order),
                    crate::ty::GenericArg::Const(_) => {}
                }
            }
        }
    }
}
