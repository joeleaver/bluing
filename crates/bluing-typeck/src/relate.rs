//! Relating types as rustc's type checking does where it decides lifetimes
//! apart (see [`bluing_ty::ty::Region::Infer`]): subtyping, which binds a
//! type variable to the other type "generalized" (its lifetimes new where
//! subtyping could change them), and the least upper bound of two types,
//! whose lifetimes are new where the two differ. Otherwise lifetimes are
//! not related: type checking leaves that to borrow checking, and
//! unification ignores them.

use bluing_hir::GenericOwner;
use bluing_ty::fold::TyFolder;
use bluing_ty::ty::{
    AdtId, CallableId, FnSig, GenericArg, InferTy, Mutability, Region, Substs, Ty, TyKind,
};
use bluing_ty::variance::Variance;

use crate::fn_ctxt::FnCtxt;

/// Which bound a lattice operation computes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Bound {
    /// The least upper bound: a type both are subtypes of.
    Lub,
    /// The greatest lower bound: a type that is a subtype of both.
    Glb,
}

impl Bound {
    fn invert(self) -> Bound {
        match self {
            Bound::Lub => Bound::Glb,
            Bound::Glb => Bound::Lub,
        }
    }
}

impl FnCtxt<'_, '_> {
    /// Makes `a` a subtype of `b`; `false` (with inference unchanged) if it
    /// cannot be.
    pub fn sub(&mut self, a: Ty, b: Ty) -> bool {
        let snapshot = self.infer.snapshot();
        if self.relate(a, b, Variance::Covariant) {
            self.infer.commit(snapshot);
            true
        } else {
            self.infer.rollback_to(snapshot);
            false
        }
    }

    /// The least upper bound of `a` and `b`; `None` (with inference
    /// unchanged) if they have none.
    pub fn lub(&mut self, a: Ty, b: Ty) -> Option<Ty> {
        let snapshot = self.infer.snapshot();
        match self.lattice(a, b, Bound::Lub) {
            Some(ty) => {
                self.infer.commit(snapshot);
                Some(ty)
            }
            None => {
                self.infer.rollback_to(snapshot);
                None
            }
        }
    }

    /// Relates `a` to `b`: a subtype of it (covariant), a supertype
    /// (contravariant) or equal (invariant).
    fn relate(&mut self, a: Ty, b: Ty, variance: Variance) -> bool {
        match variance {
            Variance::Bivariant => return true,
            Variance::Invariant => return self.unify(a, b),
            Variance::Covariant | Variance::Contravariant => {}
        }
        let a = self.shallow(a);
        let b = self.shallow(b);
        if a == b {
            return true;
        }
        match (self.kind(a), self.kind(b)) {
            (TyKind::Infer(InferTy::Ty(_)), TyKind::Infer(InferTy::Ty(_))) => self.unify(a, b),
            (TyKind::Infer(InferTy::Ty(var)), _) => {
                let generalized = self.generalize(b, variance);
                self.infer
                    .bind(&mut self.cx.interner, var, generalized)
                    .is_ok()
            }
            (_, TyKind::Infer(InferTy::Ty(var))) => {
                let generalized = self.generalize(a, variance.xform(Variance::Contravariant));
                self.infer
                    .bind(&mut self.cx.interner, var, generalized)
                    .is_ok()
            }
            (TyKind::Ref(_, x, xm), TyKind::Ref(_, y, ym)) if xm == ym => {
                self.relate(x, y, variance.xform(pointee_variance(xm)))
            }
            (TyKind::RawPtr(x, xm), TyKind::RawPtr(y, ym)) if xm == ym => {
                self.relate(x, y, variance.xform(pointee_variance(xm)))
            }
            (TyKind::Slice(x), TyKind::Slice(y)) => self.relate(x, y, variance),
            (TyKind::Array(x, xn), TyKind::Array(y, yn)) => {
                self.relate(x, y, variance) && self.infer.unify_consts(xn, yn).is_ok()
            }
            (TyKind::Tuple(xs), TyKind::Tuple(ys)) => {
                let xs = self.cx.interner.tys(xs).to_vec();
                let ys = self.cx.interner.tys(ys).to_vec();
                xs.len() == ys.len()
                    && xs
                        .into_iter()
                        .zip(ys)
                        .all(|(x, y)| self.relate(x, y, variance))
            }
            (TyKind::Adt(x, xs), TyKind::Adt(y, ys)) if x == y => {
                let variances = self.cx.variances_of(adt_owner(x));
                self.relate_args(xs, ys, &variances, variance)
            }
            (TyKind::FnDef(x, xs), TyKind::FnDef(y, ys)) if x == y => {
                let variances = self.callable_variances(x);
                self.relate_args(xs, ys, &variances, variance)
            }
            (TyKind::FnPtr(x), TyKind::FnPtr(y))
                if x.is_unsafe == y.is_unsafe
                    && x.abi == y.abi
                    && self.cx.interner.tys(x.inputs_and_output).len()
                        == self.cx.interner.tys(y.inputs_and_output).len() =>
            {
                let (xs, x_out) = sig_tys(self, x);
                let (ys, y_out) = sig_tys(self, y);
                let contra = variance.xform(Variance::Contravariant);
                xs.into_iter()
                    .zip(ys)
                    .all(|(x, y)| self.relate(x, y, contra))
                    && self.relate(x_out, y_out, variance)
            }
            _ => self.unify(a, b),
        }
    }

    fn relate_args(
        &mut self,
        xs: Substs,
        ys: Substs,
        variances: &[Variance],
        variance: Variance,
    ) -> bool {
        let xs = self.cx.interner.args(xs).to_vec();
        let ys = self.cx.interner.args(ys).to_vec();
        xs.into_iter().zip(ys).enumerate().all(|(index, (x, y))| {
            let declared = variances.get(index).copied().unwrap_or(Variance::Invariant);
            match (x, y) {
                (GenericArg::Ty(x), GenericArg::Ty(y)) => {
                    self.relate(x, y, variance.xform(declared))
                }
                (GenericArg::Const(x), GenericArg::Const(y)) => {
                    self.infer.unify_consts(x, y).is_ok()
                }
                _ => true,
            }
        })
    }

    /// `ty` with new lifetimes where relating it in a position of
    /// `variance` could change them (everywhere but invariant positions),
    /// as rustc generalizes a type before binding a variable to it.
    /// Variables inside stay as they are (rustc makes new ones related to
    /// them by subtyping, which Bluing's inference does not track).
    fn generalize(&mut self, ty: Ty, variance: Variance) -> Ty {
        self.generalize_in(ty, variance, false)
    }

    /// [`Self::generalize`]; `in_fn_ptr` inside a function pointer type,
    /// whose elided lifetimes are its own (bound) and stay.
    fn generalize_in(&mut self, ty: Ty, variance: Variance, in_fn_ptr: bool) -> Ty {
        let ty = self.shallow(ty);
        let kind = match self.kind(ty) {
            TyKind::Ref(region, pointee, m) => TyKind::Ref(
                self.generalize_region(region, variance, in_fn_ptr),
                self.generalize_in(pointee, variance.xform(pointee_variance(m)), in_fn_ptr),
                m,
            ),
            TyKind::RawPtr(pointee, m) => TyKind::RawPtr(
                self.generalize_in(pointee, variance.xform(pointee_variance(m)), in_fn_ptr),
                m,
            ),
            TyKind::Slice(element) => {
                TyKind::Slice(self.generalize_in(element, variance, in_fn_ptr))
            }
            TyKind::Array(element, len) => {
                TyKind::Array(self.generalize_in(element, variance, in_fn_ptr), len)
            }
            TyKind::Tuple(list) => {
                let tys = self.cx.interner.tys(list).to_vec();
                let tys = tys
                    .into_iter()
                    .map(|ty| self.generalize_in(ty, variance, in_fn_ptr))
                    .collect();
                TyKind::Tuple(self.cx.interner.ty_list(tys))
            }
            TyKind::Adt(adt, substs) => {
                let variances = self.cx.variances_of(adt_owner(adt));
                TyKind::Adt(
                    adt,
                    self.generalize_args(substs, &variances, variance, in_fn_ptr),
                )
            }
            TyKind::FnDef(callable, substs) => {
                let variances = self.callable_variances(callable);
                let substs = self.generalize_args(substs, &variances, variance, in_fn_ptr);
                TyKind::FnDef(callable, substs)
            }
            TyKind::FnPtr(sig) => {
                let (inputs, output) = sig_tys(self, sig);
                let contra = variance.xform(Variance::Contravariant);
                let mut tys: Vec<Ty> = inputs
                    .into_iter()
                    .map(|ty| self.generalize_in(ty, contra, true))
                    .collect();
                tys.push(self.generalize_in(output, variance, true));
                TyKind::FnPtr(FnSig {
                    inputs_and_output: self.cx.interner.ty_list(tys),
                    ..sig
                })
            }
            TyKind::Alias(mut alias) => {
                let invariant =
                    vec![Variance::Invariant; self.cx.interner.args(alias.substs).len()];
                alias.substs = self.generalize_args(alias.substs, &invariant, variance, in_fn_ptr);
                TyKind::Alias(alias)
            }
            _ => return ty,
        };
        self.intern(kind)
    }

    fn generalize_args(
        &mut self,
        substs: Substs,
        variances: &[Variance],
        variance: Variance,
        in_fn_ptr: bool,
    ) -> Substs {
        let args = self.cx.interner.args(substs).to_vec();
        let args = args
            .into_iter()
            .enumerate()
            .map(|(index, arg)| {
                let declared = variances.get(index).copied().unwrap_or(Variance::Invariant);
                let variance = variance.xform(declared);
                match arg {
                    GenericArg::Ty(ty) => {
                        GenericArg::Ty(self.generalize_in(ty, variance, in_fn_ptr))
                    }
                    GenericArg::Region(region) => {
                        GenericArg::Region(self.generalize_region(region, variance, in_fn_ptr))
                    }
                    other => other,
                }
            })
            .collect();
        self.cx.interner.substs(args)
    }

    fn generalize_region(&mut self, region: Region, variance: Variance, in_fn_ptr: bool) -> Region {
        match region {
            // A function pointer's own lifetimes, erased and error ones
            // stay; so does any in an invariant position.
            Region::Anon(_) if in_fn_ptr => region,
            Region::Erased | Region::Error => region,
            _ if variance == Variance::Invariant => region,
            _ => self.infer.new_region(),
        }
    }

    /// The least upper bound (or greatest lower bound) of two types, as
    /// rustc's lattice operations compute it.
    fn lattice(&mut self, a: Ty, b: Ty, bound: Bound) -> Option<Ty> {
        if a == b {
            return Some(a);
        }
        let a = self.shallow(a);
        let b = self.shallow(b);
        let a_var = matches!(self.kind(a), TyKind::Infer(InferTy::Ty(_)));
        let b_var = matches!(self.kind(b), TyKind::Infer(InferTy::Ty(_)));
        if a_var || b_var {
            // A new variable related to both: bound first by the type that
            // is not a variable.
            let v = self.new_var();
            let (first, second) = if a_var { (b, a) } else { (a, b) };
            let related = match bound {
                Bound::Lub => {
                    self.relate(first, v, Variance::Covariant)
                        && self.relate(second, v, Variance::Covariant)
                }
                Bound::Glb => {
                    self.relate(v, first, Variance::Covariant)
                        && self.relate(v, second, Variance::Covariant)
                }
            };
            return related.then_some(v);
        }
        let kind = match (self.kind(a), self.kind(b)) {
            (TyKind::Ref(x_region, x, xm), TyKind::Ref(y_region, y, ym)) if xm == ym => {
                let region = self.lattice_regions(x_region, y_region, bound);
                let pointee = match xm {
                    Mutability::Not => self.lattice(x, y, bound)?,
                    Mutability::Mut => self.unify(x, y).then_some(x)?,
                };
                TyKind::Ref(region, pointee, xm)
            }
            (TyKind::RawPtr(x, xm), TyKind::RawPtr(y, ym)) if xm == ym => {
                let pointee = match xm {
                    Mutability::Not => self.lattice(x, y, bound)?,
                    Mutability::Mut => self.unify(x, y).then_some(x)?,
                };
                TyKind::RawPtr(pointee, xm)
            }
            (TyKind::Slice(x), TyKind::Slice(y)) => TyKind::Slice(self.lattice(x, y, bound)?),
            (TyKind::Array(x, xn), TyKind::Array(y, yn)) => {
                let element = self.lattice(x, y, bound)?;
                self.infer.unify_consts(xn, yn).ok()?;
                TyKind::Array(element, xn)
            }
            (TyKind::Tuple(xs), TyKind::Tuple(ys)) => {
                let xs = self.cx.interner.tys(xs).to_vec();
                let ys = self.cx.interner.tys(ys).to_vec();
                if xs.len() != ys.len() {
                    return None;
                }
                let mut tys = Vec::new();
                for (x, y) in xs.into_iter().zip(ys) {
                    tys.push(self.lattice(x, y, bound)?);
                }
                TyKind::Tuple(self.cx.interner.ty_list(tys))
            }
            (TyKind::Adt(x, xs), TyKind::Adt(y, ys)) if x == y => {
                let variances = self.cx.variances_of(adt_owner(x));
                TyKind::Adt(x, self.lattice_args(xs, ys, &variances, bound)?)
            }
            (TyKind::FnDef(x, xs), TyKind::FnDef(y, ys)) if x == y => {
                let variances = self.callable_variances(x);
                TyKind::FnDef(x, self.lattice_args(xs, ys, &variances, bound)?)
            }
            (TyKind::FnPtr(x), TyKind::FnPtr(y))
                if x.is_unsafe == y.is_unsafe
                    && x.abi == y.abi
                    && !has_bound_regions(self, x)
                    && !has_bound_regions(self, y)
                    && self.cx.interner.tys(x.inputs_and_output).len()
                        == self.cx.interner.tys(y.inputs_and_output).len() =>
            {
                let (xs, x_out) = sig_tys(self, x);
                let (ys, y_out) = sig_tys(self, y);
                let mut tys = Vec::new();
                for (x, y) in xs.into_iter().zip(ys) {
                    tys.push(self.lattice(x, y, bound.invert())?);
                }
                tys.push(self.lattice(x_out, y_out, bound)?);
                TyKind::FnPtr(FnSig {
                    inputs_and_output: self.cx.interner.ty_list(tys),
                    ..x
                })
            }
            // Function pointers with their own lifetimes are related as
            // equal, as rustc does with higher-ranked types.
            _ => return self.unify(a, b).then_some(a),
        };
        Some(self.intern(kind))
    }

    fn lattice_args(
        &mut self,
        xs: Substs,
        ys: Substs,
        variances: &[Variance],
        bound: Bound,
    ) -> Option<Substs> {
        let xs = self.cx.interner.args(xs).to_vec();
        let ys = self.cx.interner.args(ys).to_vec();
        let mut args = Vec::new();
        for (index, (x, y)) in xs.into_iter().zip(ys).enumerate() {
            let declared = variances.get(index).copied().unwrap_or(Variance::Invariant);
            let arg = match (declared, x, y) {
                (Variance::Bivariant, x, _) => x,
                (Variance::Invariant, GenericArg::Ty(x), GenericArg::Ty(y)) => {
                    GenericArg::Ty(self.unify(x, y).then_some(x)?)
                }
                (Variance::Covariant, GenericArg::Ty(x), GenericArg::Ty(y)) => {
                    GenericArg::Ty(self.lattice(x, y, bound)?)
                }
                (Variance::Contravariant, GenericArg::Ty(x), GenericArg::Ty(y)) => {
                    GenericArg::Ty(self.lattice(x, y, bound.invert())?)
                }
                (Variance::Covariant, GenericArg::Region(x), GenericArg::Region(y)) => {
                    GenericArg::Region(self.lattice_regions(x, y, bound))
                }
                (Variance::Contravariant, GenericArg::Region(x), GenericArg::Region(y)) => {
                    GenericArg::Region(self.lattice_regions(x, y, bound.invert()))
                }
                (_, GenericArg::Const(x), GenericArg::Const(y)) => {
                    self.infer.unify_consts(x, y).ok()?;
                    GenericArg::Const(x)
                }
                (_, x, _) => x,
            };
            args.push(arg);
        }
        Some(self.cx.interner.substs(args))
    }

    /// The lifetime of the least upper bound of two references: their
    /// greatest lower bound (and the other way around).
    fn lattice_regions(&mut self, a: Region, b: Region, bound: Bound) -> Region {
        match bound {
            Bound::Lub => {
                if a == Region::Static {
                    b
                } else if b == Region::Static || a == b {
                    a
                } else {
                    self.infer.combine_regions(false, a, b)
                }
            }
            Bound::Glb => {
                if a == Region::Static || b == Region::Static || a == b {
                    a
                } else {
                    self.infer.combine_regions(true, a, b)
                }
            }
        }
    }

    fn callable_variances(&mut self, callable: CallableId) -> Vec<Variance> {
        let owner = match callable {
            CallableId::Fn(id) => GenericOwner::Fn(id),
            CallableId::StructCtor(id) => GenericOwner::Struct(id),
            CallableId::VariantCtor(id) => GenericOwner::Enum(self.cx.hir.variants[id].parent),
        };
        self.cx.variances_of(owner)
    }
}

fn adt_owner(adt: AdtId) -> GenericOwner {
    match adt {
        AdtId::Struct(id) => GenericOwner::Struct(id),
        AdtId::Enum(id) => GenericOwner::Enum(id),
    }
}

/// How a pointer's pointee relates when the pointer does: covariantly
/// behind `&` and `*const`, invariantly behind `&mut` and `*mut`.
fn pointee_variance(mutability: Mutability) -> Variance {
    match mutability {
        Mutability::Not => Variance::Covariant,
        Mutability::Mut => Variance::Invariant,
    }
}

fn sig_tys(fcx: &FnCtxt<'_, '_>, sig: FnSig) -> (Vec<Ty>, Ty) {
    let (inputs, output) = fcx.cx.interner.sig_parts(sig);
    (inputs.to_vec(), output)
}

/// Whether a function pointer type has lifetimes of its own (`for<'a>`,
/// as elided ones are).
fn has_bound_regions(fcx: &mut FnCtxt<'_, '_>, sig: FnSig) -> bool {
    struct FindAnon<'a> {
        interner: &'a mut bluing_ty::ty::Interner,
        found: bool,
    }
    impl TyFolder for FindAnon<'_> {
        fn interner(&mut self) -> &mut bluing_ty::ty::Interner {
            self.interner
        }

        fn fold_region(&mut self, region: Region) -> Region {
            self.found |= matches!(region, Region::Anon(_));
            region
        }
    }
    let tys = fcx.cx.interner.tys(sig.inputs_and_output).to_vec();
    let mut finder = FindAnon {
        interner: &mut fcx.cx.interner,
        found: false,
    };
    for ty in tys {
        finder.fold_ty(ty);
    }
    finder.found
}
