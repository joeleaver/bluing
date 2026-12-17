//! rustc's leak check (`region_constraints/leak_check.rs`), for the
//! coercions that ask for it (`ForceLeakCheck::Yes`: a function item or
//! pointer to a function pointer). Type checking relates lifetimes no
//! further than telling them apart, so the constraints the relation would
//! add are found by relating the two types again, lifetimes only: a
//! binder of the supertype entered with placeholders in a new universe,
//! the subtype's instantiated with new lifetimes there (rustc's
//! `TypeRelating::binders`). A placeholder that must outlive another, or a
//! lifetime that cannot name it, leaks: the coercion fails ("one type is
//! more general than the other").

use bluing_base::scc::Sccs;
use bluing_ty::binder::instantiate_sig;
use bluing_ty::ty::{FnSig, GenericArg, Interner, PlaceholderRegion, Region, Ty, TyKind};
use bluing_ty::variance::Variance;

use crate::fn_ctxt::FnCtxt;
use crate::relate::{adt_owner, pointee_variance};

/// A lifetime in the relation: each erased one is its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Node {
    Region(Region),
    Erased(u32),
}

struct Relation<'f, 'a, 'b> {
    fcx: &'f mut FnCtxt<'a, 'b>,
    /// The universe being related in; 0 outside every binder entered.
    universe: u32,
    next_universe: u32,
    nodes: Vec<(Node, u32)>,
    /// `sup -> sub` for each `sup: sub` (rustc's `MiniGraph`).
    edges: Vec<(usize, usize)>,
    erased: u32,
    /// The universe of each lifetime made new in an entered binder.
    existential: Vec<(Region, u32)>,
}

impl FnCtxt<'_, '_> {
    /// Whether relating `a` to `b` by `variance` (after the relation
    /// succeeded) leaks no placeholder (rustc's `leak_check` of the
    /// constraints the relation added).
    pub(crate) fn leak_check(&mut self, a: Ty, b: Ty, variance: Variance) -> bool {
        let mut relation = Relation {
            fcx: self,
            universe: 0,
            next_universe: 1,
            nodes: Vec::new(),
            edges: Vec::new(),
            erased: 0,
            existential: Vec::new(),
        };
        relation.relate(a, b, variance);
        if relation.next_universe == 1 {
            return true;
        }
        relation.check()
    }
}

impl Relation<'_, '_, '_> {
    fn interner(&mut self) -> &mut Interner {
        &mut self.fcx.cx.interner
    }

    fn node(&mut self, node: Node) -> usize {
        if let Some(index) = self.nodes.iter().position(|&(n, _)| n == node) {
            return index;
        }
        let universe = match node {
            Node::Region(Region::Placeholder(p)) => p.universe,
            Node::Region(region @ Region::Infer(_)) => (self.existential.iter())
                .find(|&&(r, _)| r == region)
                .map_or(0, |&(_, universe)| universe),
            _ => 0,
        };
        self.nodes.push((node, universe));
        self.nodes.len() - 1
    }

    fn region_node(&mut self, region: Region) -> usize {
        let node = match region {
            Region::Erased => {
                self.erased += 1;
                Node::Erased(self.erased)
            }
            other => Node::Region(other),
        };
        self.node(node)
    }

    /// `a` related to `b` by `variance`: `a: b` where covariant. An error
    /// lifetime (reported) relates to nothing.
    fn regions(&mut self, a: Region, b: Region, variance: Variance) {
        if a == Region::Error || b == Region::Error {
            return;
        }
        let (a, b) = (self.region_node(a), self.region_node(b));
        match variance {
            Variance::Covariant => self.edges.push((a, b)),
            Variance::Contravariant => self.edges.push((b, a)),
            Variance::Invariant => {
                self.edges.push((a, b));
                self.edges.push((b, a));
            }
            Variance::Bivariant => {}
        }
    }

    fn relate(&mut self, a: Ty, b: Ty, variance: Variance) {
        if variance == Variance::Bivariant {
            return;
        }
        let a = self.fcx.shallow(a);
        let b = self.fcx.shallow(b);
        if a == b {
            return;
        }
        let (ka, kb) = (self.fcx.kind(a), self.fcx.kind(b));
        match (ka, kb) {
            (TyKind::Ref(ra, x, m), TyKind::Ref(rb, y, _)) => {
                self.regions(ra, rb, variance);
                self.relate(x, y, variance.xform(pointee_variance(m)));
            }
            (TyKind::RawPtr(x, m), TyKind::RawPtr(y, _)) => {
                self.relate(x, y, variance.xform(pointee_variance(m)));
            }
            (TyKind::Slice(x), TyKind::Slice(y)) | (TyKind::Array(x, _), TyKind::Array(y, _)) => {
                self.relate(x, y, variance);
            }
            (TyKind::Tuple(xs), TyKind::Tuple(ys)) => {
                let xs = self.interner().tys(xs).to_vec();
                let ys = self.interner().tys(ys).to_vec();
                for (x, y) in xs.into_iter().zip(ys) {
                    self.relate(x, y, variance);
                }
            }
            (TyKind::Adt(x, xs), TyKind::Adt(_, ys)) => {
                let variances = self.fcx.cx.variances_of(adt_owner(x));
                self.args(xs, ys, &variances, variance);
            }
            (TyKind::FnDef(x, xs), TyKind::FnDef(_, ys)) => {
                let variances = self.fcx.callable_variances(x);
                self.args(xs, ys, &variances, variance);
            }
            (TyKind::Alias(x), TyKind::Alias(y)) => {
                let variances = vec![Variance::Invariant; self.interner().args(x.substs).len()];
                self.args(x.substs, y.substs, &variances, variance);
            }
            (TyKind::FnPtr(x), TyKind::FnPtr(y)) => self.binders(x, y, variance),
            _ => {}
        }
    }

    fn args(
        &mut self,
        xs: bluing_ty::ty::Substs,
        ys: bluing_ty::ty::Substs,
        variances: &[Variance],
        variance: Variance,
    ) {
        let xs = self.interner().args(xs).to_vec();
        let ys = self.interner().args(ys).to_vec();
        for (index, (x, y)) in xs.into_iter().zip(ys).enumerate() {
            let declared = variances.get(index).copied().unwrap_or(Variance::Invariant);
            match (x, y) {
                (GenericArg::Ty(x), GenericArg::Ty(y)) => {
                    self.relate(x, y, variance.xform(declared))
                }
                (GenericArg::Region(x), GenericArg::Region(y)) => {
                    self.regions(x, y, variance.xform(declared))
                }
                _ => {}
            }
        }
    }

    /// rustc's `TypeRelating::binders`: for `a <: b`, every instantiation
    /// of `b` (placeholders) must be a supertype of some instantiation of
    /// `a` (new lifetimes); for `a :> b` the other way; for equal binders,
    /// both.
    fn binders(&mut self, a: FnSig, b: FnSig, variance: Variance) {
        match variance {
            Variance::Covariant => self.enter_forall(a, b, variance, false),
            Variance::Contravariant => self.enter_forall(a, b, variance, true),
            Variance::Invariant => {
                self.enter_forall(a, b, variance, false);
                self.enter_forall(a, b, variance, true);
            }
            Variance::Bivariant => {}
        }
    }

    /// Relates `a` to `b` by `variance` in a new universe, the binder of `a`
    /// (`a_is_forall`) or of `b` instantiated with placeholders there and
    /// the other's with new lifetimes.
    fn enter_forall(&mut self, a: FnSig, b: FnSig, variance: Variance, a_is_forall: bool) {
        let outer = self.universe;
        let universe = self.next_universe;
        self.next_universe += 1;
        self.universe = universe;
        let (forall, exists) = if a_is_forall { (a, b) } else { (b, a) };
        let forall = instantiate_sig(self.interner(), forall, &mut |_, bound| {
            Region::Placeholder(PlaceholderRegion { universe, bound })
        });
        let mut fresh: Vec<(u32, Region)> = Vec::new();
        let exists = {
            let infer = &mut self.fcx.infer;
            let interner = &mut self.fcx.cx.interner;
            instantiate_sig(interner, exists, &mut |_, bound| match fresh
                .iter()
                .find(|&&(var, _)| var == bound.var)
            {
                Some(&(_, region)) => region,
                None => {
                    let region = infer.new_region();
                    fresh.push((bound.var, region));
                    region
                }
            })
        };
        self.existential
            .extend(fresh.into_iter().map(|(_, region)| (region, universe)));
        let (a, b) = if a_is_forall {
            (forall, exists)
        } else {
            (exists, forall)
        };
        let xs = self.interner().tys(a.inputs_and_output).to_vec();
        let ys = self.interner().tys(b.inputs_and_output).to_vec();
        let output = xs.len() - 1;
        for (index, (x, y)) in xs.into_iter().zip(ys).enumerate() {
            let position = if index < output {
                variance.xform(Variance::Contravariant)
            } else {
                variance
            };
            self.relate(x, y, position);
        }
        self.universe = outer;
    }

    /// rustc's `LeakCheck`: `assign_placeholder_values`, then
    /// `propagate_scc_value`, with the outer universe the root.
    fn check(&self) -> bool {
        let edges = &self.edges;
        let sccs = Sccs::new(self.nodes.len(), &|node| {
            edges
                .iter()
                .filter(|&&(from, _)| from == node)
                .map(|&(_, to)| to)
                .collect()
        });
        let count = sccs.num_sccs();
        let mut placeholders: Vec<Option<PlaceholderRegion>> = vec![None; count];
        // The least universe in each component and what flows into it.
        let mut universes: Vec<Option<u32>> = vec![None; count];
        for (index, &(node, universe)) in self.nodes.iter().enumerate() {
            let scc = sccs.scc(index);
            if universes[scc].is_none_or(|u| universe < u) {
                universes[scc] = Some(universe);
            }
            if let Node::Region(Region::Placeholder(placeholder)) = node {
                // The root universe cannot name any placeholder here.
                match placeholders[scc] {
                    Some(_) => return false,
                    None => placeholders[scc] = Some(placeholder),
                }
            }
        }
        for scc1 in 0..count {
            let mut universe = universes[scc1];
            let mut succ_bound = None;
            for scc2 in sccs.successors(scc1) {
                if let Some(u2) = universes[scc2]
                    && universe.is_none_or(|u| u2 < u)
                {
                    universe = Some(u2);
                }
                if let Some(b) = placeholders[scc2] {
                    succ_bound = Some(b);
                }
            }
            universes[scc1] = universe;
            match placeholders[scc1] {
                Some(placeholder) => {
                    if universe.is_some_and(|u| u < placeholder.universe) {
                        return false;
                    }
                    if succ_bound.is_some() {
                        return false;
                    }
                }
                None => placeholders[scc1] = succ_bound,
            }
        }
        true
    }
}
