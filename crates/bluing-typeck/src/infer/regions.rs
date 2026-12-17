//! Lifetimes in type checking: each is told apart from the others only
//! as rustc's region variables are, for the shape of the MIR built from
//! it (which reborrows and coercions there are); none is solved.

use bluing_ty::fold::{TyFolder, fold_sig};
use bluing_ty::ty::{DebruijnIndex, FnSig, Interner, Region, Ty};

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

    /// `tys`, the contents of a signature's binder, with what it binds
    /// made new lifetimes, as rustc instantiates a signature's late-bound
    /// lifetimes at each use (`instantiate_binder_with_fresh_vars`): each
    /// bound lifetime one new lifetime for all its occurrences, each erased
    /// one its own. Early-bound lifetimes are substituted by generic
    /// arguments instead.
    pub fn instantiate_regions(&mut self, interner: &mut Interner, tys: &[Ty]) -> Vec<Ty> {
        let mut folder = InstantiateRegions {
            infer: self,
            interner,
            current: DebruijnIndex::INNERMOST,
            bound: Vec::new(),
        };
        tys.iter().map(|&ty| folder.fold_ty(ty)).collect()
    }
}

struct InstantiateRegions<'a> {
    infer: &'a mut InferCtxt,
    interner: &'a mut Interner,
    /// The binder being instantiated, counted from where folding is.
    current: DebruijnIndex,
    /// The lifetime each bound one became.
    bound: Vec<(u32, Region)>,
}

impl TyFolder for InstantiateRegions<'_> {
    fn interner(&mut self) -> &mut Interner {
        self.interner
    }

    fn fold_region(&mut self, region: Region) -> Region {
        match region {
            Region::Bound(debruijn, bound) if debruijn == self.current => {
                match self.bound.iter().find(|(var, _)| *var == bound.var) {
                    Some(&(_, region)) => region,
                    None => {
                        let region = self.infer.new_region();
                        self.bound.push((bound.var, region));
                        region
                    }
                }
            }
            // A function pointer's erased lifetimes are its own.
            Region::Erased if self.current == DebruijnIndex::INNERMOST => self.infer.new_region(),
            other => other,
        }
    }

    fn fold_binder_sig(&mut self, sig: FnSig) -> FnSig {
        self.current = self.current.shifted_in();
        let sig = fold_sig(self, sig);
        self.current = self.current.shifted_out();
        sig
    }
}
