//! Variance: how subtyping between instances of a struct, enum or function
//! item follows from subtyping between each of their generic arguments, as
//! rustc's variance inference computes it: from the types the item is made
//! of (fields; parameters and return type), solved for every item at once,
//! since items are made of each other.

use std::collections::BTreeMap;

use bluing_hir::GenericOwner;
use bluing_hir::resolve::FieldOwner;

use crate::TyCx;
use crate::generics::{ParamKind, generics_of};
use crate::ty::{AdtId, Const, GenericArg, Region, Ty, TyKind};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variance {
    Covariant,
    Invariant,
    Contravariant,
    /// The argument does not matter (it is not used).
    Bivariant,
}

impl Variance {
    /// The variance of a position of variance `inner` inside a position of
    /// this variance.
    pub fn xform(self, inner: Variance) -> Variance {
        match (self, inner) {
            (Variance::Covariant, inner) => inner,
            (Variance::Contravariant, Variance::Covariant) => Variance::Contravariant,
            (Variance::Contravariant, Variance::Contravariant) => Variance::Covariant,
            (Variance::Contravariant, other) => other,
            (Variance::Invariant, _) => Variance::Invariant,
            (Variance::Bivariant, _) => Variance::Bivariant,
        }
    }

    /// The variance satisfying both: what two uses of a parameter make it.
    fn glb(self, other: Variance) -> Variance {
        match (self, other) {
            (Variance::Invariant, _) | (_, Variance::Invariant) => Variance::Invariant,
            (Variance::Covariant, Variance::Contravariant)
            | (Variance::Contravariant, Variance::Covariant) => Variance::Invariant,
            (x, Variance::Bivariant) | (Variance::Bivariant, x) => x,
            (x, _) => x,
        }
    }
}

impl TyCx<'_> {
    /// The variance of each generic parameter of a struct, enum or
    /// function (a method's include its impl's or trait's).
    pub fn variances_of(&mut self, owner: GenericOwner) -> Vec<Variance> {
        if self.variances.is_none() {
            let solved = self.solve_variances();
            self.variances = Some(solved);
        }
        let variances = self.variances.as_ref().expect("solved above");
        variances.get(&owner).cloned().unwrap_or_default()
    }

    fn solve_variances(&mut self) -> BTreeMap<GenericOwner, Vec<Variance>> {
        let hir = self.hir;
        // Each item and what it is made of, in the variance each part is
        // in.
        let mut items: Vec<(GenericOwner, Vec<(Ty, Variance)>)> = Vec::new();
        for (id, _) in hir.structs.iter() {
            let fields = self.items.fields[&FieldOwner::Struct(id)].clone();
            let parts = fields
                .into_iter()
                .map(|ty| (ty, Variance::Covariant))
                .collect();
            items.push((GenericOwner::Struct(id), parts));
        }
        for (id, e) in hir.enums.iter() {
            let parts = e
                .variants
                .iter()
                .flat_map(|&variant| self.items.fields[&FieldOwner::Variant(variant)].clone())
                .map(|ty| (ty, Variance::Covariant))
                .collect();
            items.push((GenericOwner::Enum(id), parts));
        }
        for (id, _) in hir.functions.iter() {
            let Some(&sig) = self.items.fn_sigs.get(id) else {
                continue;
            };
            let (inputs, output) = self.interner.sig_parts(sig);
            let mut parts: Vec<(Ty, Variance)> = inputs
                .iter()
                .map(|&ty| (ty, Variance::Contravariant))
                .collect();
            parts.push((output, Variance::Covariant));
            items.push((GenericOwner::Fn(id), parts));
        }
        let mut solutions: BTreeMap<GenericOwner, Vec<Variance>> = items
            .iter()
            .map(|(owner, _)| {
                let count = generics_of(hir, *owner).params.len();
                (*owner, vec![Variance::Bivariant; count])
            })
            .collect();
        let mut changed = true;
        while changed {
            changed = false;
            for (owner, parts) in &items {
                let mut found = Vec::new();
                for &(ty, variance) in parts {
                    self.constraints_from_ty(ty, variance, &solutions, &mut found);
                }
                let current = solutions.get_mut(owner).expect("every item has a solution");
                for (index, variance) in found {
                    let Some(old) = current.get(index as usize).copied() else {
                        continue;
                    };
                    let new = old.glb(variance);
                    if new != old {
                        current[index as usize] = new;
                        changed = true;
                    }
                }
            }
        }
        for (owner, variances) in &mut solutions {
            let generics = generics_of(hir, *owner);
            for (param, variance) in generics.params.iter().zip(variances.iter_mut()) {
                // Const parameters are invariant; functions may leave
                // parameters unused, which makes them invariant too.
                if matches!(param.kind, ParamKind::Const { .. })
                    || (matches!(owner, GenericOwner::Fn(_)) && *variance == Variance::Bivariant)
                {
                    *variance = Variance::Invariant;
                }
            }
        }
        solutions
    }

    /// The uses of generic parameters (by index) in `ty`, in a position of
    /// `variance`, given the variances found so far.
    fn constraints_from_ty(
        &self,
        ty: Ty,
        variance: Variance,
        solutions: &BTreeMap<GenericOwner, Vec<Variance>>,
        found: &mut Vec<(u32, Variance)>,
    ) {
        match self.interner.kind(ty).clone() {
            TyKind::Ref(region, pointee, mutability) => {
                self.constraints_from_region(region, variance, found);
                let inner = match mutability {
                    crate::ty::Mutability::Not => variance,
                    crate::ty::Mutability::Mut => variance.xform(Variance::Invariant),
                };
                self.constraints_from_ty(pointee, inner, solutions, found);
            }
            TyKind::RawPtr(pointee, mutability) => {
                let inner = match mutability {
                    crate::ty::Mutability::Not => variance,
                    crate::ty::Mutability::Mut => variance.xform(Variance::Invariant),
                };
                self.constraints_from_ty(pointee, inner, solutions, found);
            }
            TyKind::Array(element, _) | TyKind::Slice(element) => {
                self.constraints_from_ty(element, variance, solutions, found);
            }
            TyKind::Tuple(list) => {
                for &element in self.interner.tys(list) {
                    self.constraints_from_ty(element, variance, solutions, found);
                }
            }
            TyKind::Adt(adt, substs) => {
                let owner = match adt {
                    AdtId::Struct(id) => GenericOwner::Struct(id),
                    AdtId::Enum(id) => GenericOwner::Enum(id),
                };
                let declared = solutions.get(&owner);
                for (index, &arg) in self.interner.args(substs).iter().enumerate() {
                    let declared = declared
                        .and_then(|d| d.get(index))
                        .copied()
                        .unwrap_or(Variance::Invariant);
                    self.constraints_from_arg(arg, variance.xform(declared), solutions, found);
                }
            }
            TyKind::Alias(alias) => {
                let invariant = variance.xform(Variance::Invariant);
                for &arg in self.interner.args(alias.substs) {
                    self.constraints_from_arg(arg, invariant, solutions, found);
                }
            }
            TyKind::FnPtr(sig) => {
                let (inputs, output) = self.interner.sig_parts(sig);
                let contra = variance.xform(Variance::Contravariant);
                for &input in inputs {
                    self.constraints_from_ty(input, contra, solutions, found);
                }
                self.constraints_from_ty(output, variance, solutions, found);
            }
            TyKind::Param(index) => found.push((index.0, variance)),
            TyKind::Bool
            | TyKind::Char
            | TyKind::Str
            | TyKind::Never
            | TyKind::Int(_)
            | TyKind::Uint(_)
            | TyKind::Float(_)
            | TyKind::FnDef(..)
            | TyKind::Infer(_)
            | TyKind::Error => {}
        }
    }

    fn constraints_from_arg(
        &self,
        arg: GenericArg,
        variance: Variance,
        solutions: &BTreeMap<GenericOwner, Vec<Variance>>,
        found: &mut Vec<(u32, Variance)>,
    ) {
        match arg {
            GenericArg::Ty(ty) => self.constraints_from_ty(ty, variance, solutions, found),
            GenericArg::Region(region) => self.constraints_from_region(region, variance, found),
            GenericArg::Const(
                Const::Param(_)
                | Const::Value(_)
                | Const::Unevaluated(_)
                | Const::Infer(_)
                | Const::Error,
            ) => {}
        }
    }

    fn constraints_from_region(
        &self,
        region: Region,
        variance: Variance,
        found: &mut Vec<(u32, Variance)>,
    ) {
        if let Region::Param(index) = region {
            found.push((index.0, variance));
        }
    }
}
