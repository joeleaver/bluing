//! Lifetimes in type checking: each is told apart from the others only
//! as rustc's region variables are, for the shape of the MIR built from
//! it (which reborrows and coercions there are); none is solved.

use bluing_ty::fold::{TyFolder, super_fold_ty};
use bluing_ty::ty::{Interner, Region, Ty, TyKind};

use super::InferCtxt;

impl InferCtxt {
    /// A new lifetime, different from every other: where rustc's type
    /// checking makes a region variable.
    pub fn new_region(&mut self) -> Region {
        self.regions += 1;
        Region::Infer(self.regions - 1)
    }

    /// How many lifetimes [`InferCtxt::new_region`] has made: the number of
    /// the next one.
    pub fn region_count(&self) -> u32 {
        self.regions
    }

    /// Counts `count` lifetimes made from [`InferCtxt::region_count`] on by
    /// lowering a type written in the body.
    pub fn reserve_regions(&mut self, count: u32) {
        self.regions += count;
    }

    /// The lifetime that is the least upper bound (`lub`) or greatest
    /// lower bound of two different ones neither of which is `'static`.
    pub fn combine_regions(&mut self, lub: bool, a: Region, b: Region) -> Region {
        if let Some(&(.., c)) = self
            .combined
            .iter()
            .find(|&&(l, x, y, _)| l == lub && x == a && y == b)
        {
            return c;
        }
        let c = self.new_region();
        self.combined.push((lub, a, b, c));
        c
    }

    /// `tys` with the lifetimes their item leaves open made new, as rustc
    /// instantiates a signature's late-bound lifetimes (and an impl
    /// header's elided ones) at each use: each elided lifetime one new
    /// lifetime for all its occurrences, each erased one its own. Named
    /// lifetimes are substituted by generic arguments instead.
    pub fn instantiate_regions(&mut self, interner: &mut Interner, tys: &[Ty]) -> Vec<Ty> {
        let mut folder = InstantiateRegions {
            infer: self,
            interner,
            anon: Vec::new(),
        };
        tys.iter().map(|&ty| folder.fold_ty(ty)).collect()
    }
}

struct InstantiateRegions<'a> {
    infer: &'a mut InferCtxt,
    interner: &'a mut Interner,
    /// The lifetime each elided one became.
    anon: Vec<(u32, Region)>,
}

impl TyFolder for InstantiateRegions<'_> {
    fn interner(&mut self) -> &mut Interner {
        self.interner
    }

    fn fold_ty(&mut self, ty: Ty) -> Ty {
        match self.interner.kind(ty) {
            // A function pointer's elided lifetimes are its own (bound).
            TyKind::FnPtr(_) => ty,
            _ => super_fold_ty(self, ty),
        }
    }

    fn fold_region(&mut self, region: Region) -> Region {
        match region {
            Region::Anon(n) => match self.anon.iter().find(|(m, _)| *m == n) {
                Some(&(_, region)) => region,
                None => {
                    let region = self.infer.new_region();
                    self.anon.push((n, region));
                    region
                }
            },
            Region::Erased => self.infer.new_region(),
            other => other,
        }
    }
}
