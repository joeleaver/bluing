//! The generic arguments of paths in bodies: written ones (`f::<u8>`,
//! `Option::<u8>::None`, `Vec::<_>::new`), or fresh inference variables.

use bluing_base::{Code, TextRange};
use bluing_hir::GenericOwner;
use bluing_hir::hir::{GenericArgs, Path};
use bluing_ty::generics::generics_of;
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
}
