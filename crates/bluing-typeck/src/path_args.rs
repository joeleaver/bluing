//! The generic arguments of paths in bodies: written ones (`f::<u8>`,
//! `Option::<u8>::None`, `Vec::<_>::new`), or fresh inference variables.

use bluing_base::lint::Lint;
use bluing_base::{Code, TextRange};
use bluing_hir::GenericOwner;
use bluing_hir::hir::{GenericArg as HirArg, GenericArgs, Path};
use bluing_ty::generics::{ParamKind, generics_of};
use bluing_ty::lower::{LowerCtx, PathSource, Placeholder, RegionMode};
use bluing_ty::ty::{GenericArg, Substs};

use crate::fn_ctxt::FnCtxt;

impl FnCtxt<'_, '_> {
    /// Arguments for the generics of `owner`: `parent`'s for the parameters
    /// of its parent item (fresh variables if `None`), then those written in
    /// `args`, or fresh variables when none are written.
    pub fn path_substs(
        &mut self,
        owner: GenericOwner,
        args: Option<&GenericArgs>,
        range: TextRange,
        parent: Option<Substs>,
    ) -> Substs {
        self.path_substs_in(owner, args, range, parent, false)
    }

    /// [`Self::path_substs`], for the arguments of a method call's segment
    /// when `method_call`.
    pub fn path_substs_in(
        &mut self,
        owner: GenericOwner,
        args: Option<&GenericArgs>,
        range: TextRange,
        parent: Option<Substs>,
        method_call: bool,
    ) -> Substs {
        let fresh = crate::traits::fresh_substs(self.cx, &mut self.infer, owner);
        let generics = generics_of(self.cx.hir, owner);
        let own_start = generics.own_start as usize;
        let mut prefix: Vec<GenericArg> = match parent {
            Some(parent) => self.cx.interner.args(parent).to_vec(),
            None => self.cx.interner.args(fresh)[..own_start].to_vec(),
        };
        prefix.truncate(own_start);
        let Some(args) = args else {
            prefix.extend_from_slice(&self.cx.interner.args(fresh)[own_start..]);
            return self.cx.interner.substs(prefix);
        };
        let explicit_late_bound = self.check_explicit_late_bound(owner, args, method_call);
        let first_region = self.infer.region_count();
        let infer = &mut self.infer;
        let mut new_var = |interner: &mut bluing_ty::ty::Interner| infer.new_ty_var(interner);
        let mut cx = LowerCtx::new(
            self.body.file,
            PathSource::Body(self.body),
            Some(&self.generics),
            RegionMode::Infer(first_region),
            Placeholder::Infer(&mut new_var),
        );
        cx.explicit_late_bound = explicit_late_bound;
        let substs = self
            .cx
            .generic_args(&mut cx, owner, Some(args), range, prefix);
        let regions = cx.next_anon;
        drop(cx);
        self.infer.reserve_regions(regions);
        // Types written in the arguments must be well-formed too.
        for arg in self.cx.interner.args(substs).to_vec() {
            if let GenericArg::Ty(ty) = arg {
                self.register_wf(ty, range);
            }
        }
        substs
    }

    /// Reports generic arguments on the segments of `path` that cannot take
    /// them: all but those at the indexes in `allowed`. Returns whether
    /// there were none.
    pub fn check_segment_args(&mut self, path: &Path, allowed: &[usize]) -> bool {
        let mut ok = true;
        for (index, segment) in path.segments.iter().enumerate() {
            if segment.args.is_some() && !allowed.contains(&index) {
                let message = format!("generic arguments are not allowed on `{}`", segment.name);
                self.error(segment.range, Code::GenericArgs, message);
                ok = false;
            }
        }
        ok
    }

    /// The written arguments of an enum variant's path: on the variant
    /// (`None::<u8>`) or on the enum (`Option::<u8>::None`), not both.
    pub fn variant_args<'p>(&mut self, path: &'p Path) -> Option<&'p GenericArgs> {
        let count = path.segments.len();
        let last = count - 1;
        let on_variant = path.segments[last].args.as_ref();
        let on_enum = (count >= 2)
            .then(|| path.segments[last - 1].args.as_ref())
            .flatten();
        let allowed: Vec<usize> = if count >= 2 {
            vec![last - 1, last]
        } else {
            vec![last]
        };
        self.check_segment_args(path, &allowed);
        if let (Some(_), Some(_)) = (on_variant, on_enum) {
            let message = "generic arguments may be given on the enum or on its variant, not both";
            self.error(path.range, Code::GenericArgs, message);
            return None;
        }
        on_variant.or(on_enum)
    }

    /// rustc's `prohibit_explicit_late_bound_lifetimes`: lifetime arguments
    /// for a function with late-bound lifetimes are an error (E0794) in a
    /// path that does not give each early-bound lifetime one, and the
    /// `late_bound_lifetime_arguments` lint otherwise. Returns whether
    /// there are such arguments.
    fn check_explicit_late_bound(
        &mut self,
        owner: GenericOwner,
        args: &GenericArgs,
        method_call: bool,
    ) -> bool {
        let GenericOwner::Fn(id) = owner else {
            return false;
        };
        let first_lifetime = args.args.iter().find_map(|arg| match arg {
            HirArg::Lifetime(lifetime) => Some(lifetime.range),
            _ => None,
        });
        let Some(first_lifetime) = first_lifetime else {
            return false;
        };
        if !has_late_bound_regions(self.cx, id) {
            return false;
        }
        // rustc points at the first argument, a lifetime since they come
        // first.
        let range = match args.args.first() {
            Some(HirArg::Lifetime(lifetime)) => lifetime.range,
            _ => first_lifetime,
        };
        let written = (args.args.iter())
            .filter(|arg| matches!(arg, HirArg::Lifetime(_)))
            .count();
        let early = (generics_of(self.cx.hir, owner).own().iter())
            .filter(|param| param.kind == ParamKind::Lifetime)
            .count();
        let message = "cannot specify lifetime arguments explicitly if late bound lifetime parameters are present";
        if !method_call && written != early {
            self.error(range, Code::GenericArgs, message);
        } else {
            self.lint(range, Lint::LateBoundLifetimeArguments, message);
        }
        true
    }
}

/// Whether a function has late-bound lifetimes (rustc's
/// `has_late_bound_regions`): named ones, or elided ones its signature
/// binds.
fn has_late_bound_regions(cx: &bluing_ty::TyCx<'_>, id: bluing_hir::FnId) -> bool {
    if !bluing_ty::generics::late_bound_lifetimes(cx.hir, id).is_empty() {
        return true;
    }
    let sig = cx.items.fn_sigs[id];
    let tys = cx.interner.tys(sig.inputs_and_output);
    !bluing_ty::binder::bound_vars(&cx.interner, tys).is_empty()
}
