//! Paths in expressions and function calls.

use bluing_base::{Code, TextRange};
use bluing_hir::body::ExprId;
use bluing_hir::hir::{Fields, GenericArgs, Path};
use bluing_hir::resolve::{FieldOwner, Res, SelfTyOf};
use bluing_hir::{DefId, FnId, GenericOwner, StructId, VariantId};
use bluing_ty::fold::subst;
use bluing_ty::ty::{AdtId, CallableId, Substs, Ty, TyKind};

use crate::fn_ctxt::FnCtxt;
use crate::results::AutoBorrow;

impl FnCtxt<'_, '_> {
    pub fn check_value_path(&mut self, expr: ExprId, path: &Path) -> Ty {
        let Some(res) = self.body.path_res(path) else {
            return self.cx.interner.error();
        };
        if res.unresolved_segments > 0 {
            return self.check_assoc_path(expr, path, res);
        }
        let last = path.segments.len() - 1;
        let range = self.expr_range(expr);
        match res.base {
            Res::Def(DefId::Fn(id)) => {
                self.check_segment_args(path, &[last]);
                let args = path.segments[last].args.as_ref();
                self.fn_item(range, id, args, None)
            }
            Res::Def(DefId::Struct(id)) => {
                self.check_segment_args(path, &[last]);
                let args = path.segments[last].args.as_ref();
                self.struct_ctor(range, id, args)
            }
            Res::Def(DefId::Variant(id)) => {
                let args = self.variant_args(path);
                self.variant_ctor(range, id, args)
            }
            _ if !self.check_segment_args(path, &[]) => self.cx.interner.error(),
            Res::Def(DefId::Const(id)) => {
                let ty = self.cx.items.const_tys[id];
                self.normalize(ty, range)
            }
            Res::Def(DefId::Static(id)) => {
                if self.cx.hir.statics[id].is_mut {
                    self.require_unsafe(range, "use of a mutable static");
                }
                self.cx.items.static_tys[id]
            }
            Res::SelfTy(SelfTyOf::Impl(id)) => {
                // `Self` as a value: the constructor of a tuple or unit struct.
                let self_ty = self.cx.impl_self_ty(id);
                let self_ty = self
                    .cx
                    .self_ty_in(self.body, self.body.file, range, self_ty);
                match self.kind(self_ty) {
                    TyKind::Adt(AdtId::Struct(s), substs)
                        if !matches!(self.cx.hir.structs[s].fields, Fields::Record(_)) =>
                    {
                        self.check_self_ctor_visible(range, s);
                        self.ctor_ty(
                            CallableId::StructCtor(s),
                            &self.cx.hir.structs[s].fields.clone(),
                            self_ty,
                            substs,
                        )
                    }
                    _ => {
                        let message =
                            "`Self` is not a tuple or unit struct here, so it is not a value";
                        self.error(range, Code::WrongKind, message);
                        self.cx.interner.error()
                    }
                }
            }
            // In a struct's or enum's definition (an anonymous constant in
            // it), `Self` is only a type (rustc's `SelfTyAlias`).
            Res::SelfTy(SelfTyOf::Struct(_) | SelfTyOf::Enum(_)) => {
                let message = "expected value, found self type `Self`";
                self.error(range, Code::WrongKind, message);
                self.cx.interner.error()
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

    /// The type of a function item: its generics instantiated (with `args`
    /// if written, and `parent` for an associated function's impl), and its
    /// bounds required at `range`.
    pub fn fn_item(
        &mut self,
        range: TextRange,
        id: FnId,
        args: Option<&GenericArgs>,
        parent: Option<Substs>,
    ) -> Ty {
        let owner = GenericOwner::Fn(id);
        let substs = self.path_substs(owner, args, range, parent);
        // The impl's bounds were required where its arguments were chosen.
        match parent {
            Some(_) => self.register_own_predicates(owner, substs, range),
            None => self.register_predicates(owner, substs, range),
        }
        self.intern(TyKind::FnDef(CallableId::Fn(id), substs))
    }

    fn struct_ctor(&mut self, range: TextRange, id: StructId, args: Option<&GenericArgs>) -> Ty {
        let owner = GenericOwner::Struct(id);
        let substs = self.path_substs(owner, args, range, None);
        self.register_predicates(owner, substs, range);
        let adt = self.intern(TyKind::Adt(AdtId::Struct(id), substs));
        let fields = self.cx.hir.structs[id].fields.clone();
        self.ctor_ty(CallableId::StructCtor(id), &fields, adt, substs)
    }

    fn variant_ctor(&mut self, range: TextRange, id: VariantId, args: Option<&GenericArgs>) -> Ty {
        let parent = self.cx.hir.variants[id].parent;
        let owner = GenericOwner::Enum(parent);
        let substs = self.path_substs(owner, args, range, None);
        self.register_predicates(owner, substs, range);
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
            TyKind::FnDef(callable, substs) => {
                let range = self.expr_range(expr);
                self.callable_sig(callable, substs, range)
            }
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
                    // A reborrowed argument's borrow is two-phase.
                    if let Some(adjustment) = self.results.adjustments.get_mut(arg)
                        && adjustment.borrow
                            == Some(AutoBorrow::Ref(bluing_ty::ty::Mutability::Mut))
                    {
                        adjustment.two_phase = true;
                    }
                }
                None => {
                    self.check_expr(arg);
                }
            }
        }
    }

    /// The parameter and return types of a function or constructor,
    /// normalized for the code at `range`.
    pub fn callable_sig(
        &mut self,
        callable: CallableId,
        substs: Substs,
        range: TextRange,
    ) -> (Vec<Ty>, Ty) {
        let hir = self.cx.hir;
        let (field_owner, adt) = match callable {
            CallableId::Fn(id) => {
                let sig = self.cx.items.fn_sigs[id];
                let all = self.cx.interner.tys(sig.inputs_and_output).to_vec();
                // The signature's elided lifetimes are new at each use, as
                // its generic arguments are.
                let all = self.infer.instantiate_regions(&mut self.cx.interner, &all);
                let all: Vec<Ty> = all
                    .into_iter()
                    .map(|ty| {
                        let ty = subst(&mut self.cx.interner, ty, substs);
                        self.normalize(ty, range)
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
                self.normalize(ty, range)
            })
            .collect();
        (inputs, self.intern(TyKind::Adt(adt, substs)))
    }
}
