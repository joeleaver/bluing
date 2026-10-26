//! Paths in expressions and function calls.

use bluing_base::Code;
use bluing_hir::body::ExprId;
use bluing_hir::hir::{Fields, Path};
use bluing_hir::resolve::{FieldOwner, Res, SelfTyOf};
use bluing_hir::{DefId, FnId, GenericOwner, StructId, VariantId};
use bluing_ty::fold::subst;
use bluing_ty::generics::{ParamKind, generics_of};
use bluing_ty::ty::{AdtId, CallableId, GenericArg, Region, Substs, Ty, TyKind};

use crate::fn_ctxt::FnCtxt;

impl FnCtxt<'_, '_> {
    fn not_yet(&mut self, expr: ExprId, message: &str) -> Ty {
        let range = self.expr_range(expr);
        self.error(range, Code::NotYetSupported, message);
        self.cx.interner.error()
    }

    /// Erased arguments for an owner whose only parameters are lifetimes, or
    /// `None` if it has type or const parameters (generics, milestone 3c).
    pub fn lifetime_only_substs(&mut self, owner: GenericOwner) -> Option<Substs> {
        let generics = generics_of(self.cx.hir, owner);
        let mut args = Vec::new();
        for param in &generics.params {
            match param.kind {
                ParamKind::Lifetime => args.push(GenericArg::Region(Region::Erased)),
                _ => return None,
            }
        }
        Some(self.cx.interner.substs(args))
    }

    pub fn check_value_path(&mut self, expr: ExprId, path: &Path) -> Ty {
        let Some(res) = self.body.path_res(path) else {
            return self.cx.interner.error();
        };
        if path.segments.iter().any(|segment| segment.args.is_some()) {
            return self.not_yet(
                expr,
                "generic arguments in expression paths are not supported yet",
            );
        }
        if res.unresolved_segments > 0 {
            return self.check_assoc_path(expr, path, res);
        }
        match res.base {
            Res::Def(DefId::Fn(id)) => self.fn_item(expr, id),
            Res::Def(DefId::Const(id)) => {
                let ty = self.cx.items.const_tys[id];
                self.erase_regions(ty)
            }
            Res::Def(DefId::Static(id)) => {
                if self.cx.hir.statics[id].is_mut {
                    let range = self.expr_range(expr);
                    self.require_unsafe(range, "use of a mutable static");
                }
                let ty = self.cx.items.static_tys[id];
                self.erase_regions(ty)
            }
            Res::Def(DefId::Struct(id)) => self.struct_ctor(expr, id),
            Res::Def(DefId::Variant(id)) => self.variant_ctor(expr, id),
            Res::SelfTy(SelfTyOf::Impl(id)) => {
                // `Self` as a value: the constructor of a tuple or unit struct.
                let self_ty = self.cx.impl_self_ty(id);
                let self_ty = self.erase_regions(self_ty);
                match self.kind(self_ty) {
                    TyKind::Adt(AdtId::Struct(s), substs)
                        if !matches!(self.cx.hir.structs[s].fields, Fields::Record(_)) =>
                    {
                        let range = self.expr_range(expr);
                        self.check_self_ctor_visible(range, s);
                        self.ctor_ty(
                            CallableId::StructCtor(s),
                            &self.cx.hir.structs[s].fields.clone(),
                            self_ty,
                            substs,
                        )
                    }
                    _ => {
                        let range = self.expr_range(expr);
                        let message =
                            "`Self` is not a tuple or unit struct here, so it is not a value";
                        self.error(range, Code::WrongKind, message);
                        self.cx.interner.error()
                    }
                }
            }
            Res::GenericParam(id) => {
                // A const parameter used as a value.
                match self.cx.items.const_param_tys.get(&id) {
                    Some(&ty) => ty,
                    None => self.cx.interner.error(),
                }
            }
            // Anything else was reported during name resolution.
            _ => self.cx.interner.error(),
        }
    }

    pub fn fn_item(&mut self, expr: ExprId, id: FnId) -> Ty {
        match self.lifetime_only_substs(GenericOwner::Fn(id)) {
            Some(substs) => self.intern(TyKind::FnDef(CallableId::Fn(id), substs)),
            None => self.not_yet(expr, "using generic functions is not supported yet"),
        }
    }

    fn struct_ctor(&mut self, expr: ExprId, id: StructId) -> Ty {
        let Some(substs) = self.lifetime_only_substs(GenericOwner::Struct(id)) else {
            return self.not_yet(
                expr,
                "constructing values of generic types is not supported yet",
            );
        };
        let adt = self.intern(TyKind::Adt(AdtId::Struct(id), substs));
        let fields = self.cx.hir.structs[id].fields.clone();
        self.ctor_ty(CallableId::StructCtor(id), &fields, adt, substs)
    }

    fn variant_ctor(&mut self, expr: ExprId, id: VariantId) -> Ty {
        let parent = self.cx.hir.variants[id].parent;
        let Some(substs) = self.lifetime_only_substs(GenericOwner::Enum(parent)) else {
            return self.not_yet(
                expr,
                "constructing values of generic types is not supported yet",
            );
        };
        let adt = self.intern(TyKind::Adt(AdtId::Enum(parent), substs));
        let fields = self.cx.hir.variants[id].fields.clone();
        self.ctor_ty(CallableId::VariantCtor(id), &fields, adt, substs)
    }

    /// A unit struct or variant is a value of its type; a tuple one is a
    /// constructor function.
    pub fn ctor_ty(
        &mut self,
        callable: CallableId,
        fields: &Fields,
        adt: Ty,
        substs: Substs,
    ) -> Ty {
        match fields {
            Fields::Unit => adt,
            _ => self.intern(TyKind::FnDef(callable, substs)),
        }
    }

    pub fn check_call(&mut self, expr: ExprId, callee: ExprId, args: &[ExprId]) -> Ty {
        let callee_ty = self.check_expr(callee);
        let is_unsafe = match self.kind(callee_ty) {
            TyKind::FnDef(CallableId::Fn(id), _) => self.cx.items.fn_sigs[id].is_unsafe,
            TyKind::FnPtr(sig) => sig.is_unsafe,
            _ => false,
        };
        if is_unsafe {
            let range = self.expr_range(expr);
            self.require_unsafe(range, "a call to an `unsafe` function");
        }
        let (inputs, output) = match self.kind(callee_ty) {
            TyKind::FnDef(callable, substs) => self.callable_sig(callable, substs),
            TyKind::FnPtr(sig) => {
                let (inputs, output) = self.cx.interner.sig_parts(sig);
                (inputs.to_vec(), output)
            }
            TyKind::Error => {
                for &arg in args {
                    self.check_expr(arg);
                }
                return self.cx.interner.error();
            }
            _ => {
                let range = self.expr_range(callee);
                let message = format!("expected a function, found `{}`", self.display(callee_ty));
                self.error(range, Code::TypeMismatch, message);
                for &arg in args {
                    self.check_expr(arg);
                }
                return self.cx.interner.error();
            }
        };
        self.check_args(expr, &inputs, args);
        output
    }

    /// Checks arguments against parameter types, and their number.
    pub fn check_args(&mut self, expr: ExprId, inputs: &[Ty], args: &[ExprId]) {
        if inputs.len() != args.len() {
            let range = self.expr_range(expr);
            let message = format!(
                "this function takes {} argument{} but {} were supplied",
                inputs.len(),
                if inputs.len() == 1 { "" } else { "s" },
                args.len()
            );
            self.error(range, Code::ArgCount, message);
        }
        for (i, &arg) in args.iter().enumerate() {
            match inputs.get(i) {
                Some(&input) => {
                    self.check_expr_coercible(arg, input);
                }
                None => {
                    self.check_expr(arg);
                }
            }
        }
    }

    /// The parameter and return types of a function or constructor.
    pub fn callable_sig(&mut self, callable: CallableId, substs: Substs) -> (Vec<Ty>, Ty) {
        let hir = self.cx.hir;
        let (field_owner, adt) = match callable {
            CallableId::Fn(id) => {
                let sig = self.cx.items.fn_sigs[id];
                let all = self.cx.interner.tys(sig.inputs_and_output).to_vec();
                let all: Vec<Ty> = all
                    .into_iter()
                    .map(|ty| {
                        let ty = subst(&mut self.cx.interner, ty, substs);
                        self.erase_regions(ty)
                    })
                    .collect();
                let (output, inputs) = all.split_last().expect("a signature has a return type");
                return (inputs.to_vec(), *output);
            }
            CallableId::StructCtor(id) => (FieldOwner::Struct(id), AdtId::Struct(id)),
            CallableId::VariantCtor(id) => (
                FieldOwner::Variant(id),
                AdtId::Enum(hir.variants[id].parent),
            ),
        };
        let fields = self.cx.items.fields[&field_owner].clone();
        let inputs = fields
            .into_iter()
            .map(|ty| {
                let ty = subst(&mut self.cx.interner, ty, substs);
                self.erase_regions(ty)
            })
            .collect();
        (inputs, self.intern(TyKind::Adt(adt, substs)))
    }
}
