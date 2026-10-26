//! The state of checking one body, and the helpers every part of the checker
//! shares: errors, unification, coercion and expectations.

use bluing_base::{Code, Diagnostic, TextRange};
use bluing_hir::body::{Body, BodyOwner, BreakTarget, ExprId, LocalId};
use bluing_hir::hir::Container;
use bluing_hir::{GenericOwner, ModuleId};
use bluing_ty::TyCx;
use bluing_ty::generics::{Generics, generics_of};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{Substs, Ty, TyKind};

use crate::coerce::CoerceMany;
use crate::infer::InferCtxt;
use crate::results::TypeckResults;
use crate::traits::{Fulfillment, Obligation, Solver};

/// What the context of an expression expects its type to be. It guides
/// inference (an empty array, a literal) without being a requirement; the
/// requirement is checked where the value is used.
#[derive(Clone, Copy, Debug)]
pub enum Expectation {
    None,
    Has(Ty),
}

/// A loop or labeled block that `break` can leave.
pub struct Breakable {
    pub target: BreakTarget,
    /// Collects the values `break` gives a `loop` or labeled block. `None`
    /// for `while`, whose `break` takes no value.
    pub coerce: Option<CoerceMany>,
    /// Whether any `break` targets it.
    pub may_break: bool,
}

pub struct FnCtxt<'cx, 'a> {
    pub cx: &'cx mut TyCx<'a>,
    pub body: &'cx Body,
    /// The module the body is in, for visibility.
    pub module: ModuleId,
    pub generics: Generics,
    pub infer: InferCtxt,
    pub results: TypeckResults,
    /// The function's return type; `None` in a constant's initializer.
    pub ret_ty: Option<Ty>,
    pub breakables: Vec<Breakable>,
    /// Whether the code is inside an `unsafe` block or function.
    pub in_unsafe: bool,
    /// Whether the code checked so far always diverges (returns, breaks,
    /// loops forever) before reaching the current point.
    pub diverges: bool,
    /// Integer literals with their magnitude and whether they are negated,
    /// to check they fit their final type.
    pub int_literals: Vec<(ExprId, u128, bool)>,
    /// Float literals with their digits, for the same check.
    pub float_literals: Vec<(ExprId, String)>,
    /// Negated expressions whose type was an unresolved integer variable,
    /// checked once types are final.
    pub deferred_negations: Vec<ExprId>,
    /// How many diagnostics there were before this body, to tell whether
    /// it has errors.
    pub reported_before: usize,
    /// The where clauses that hold in the body.
    pub param_env: Vec<Predicate>,
    /// Trait obligations still to prove.
    pub fulfillment: Fulfillment,
}

impl<'cx, 'a> FnCtxt<'cx, 'a> {
    pub fn new(cx: &'cx mut TyCx<'a>, body: &'cx Body) -> Self {
        let hir = cx.hir;
        let (module, generic_owner) = match body.owner {
            BodyOwner::Fn(id) => (
                container_module(hir, hir.functions[id].container),
                Some(GenericOwner::Fn(id)),
            ),
            BodyOwner::Const(id) => {
                let container = hir.consts[id].container;
                let owner = match container {
                    Container::Module(_) => None,
                    Container::Trait(t) => Some(GenericOwner::Trait(t)),
                    Container::Impl(i) => Some(GenericOwner::Impl(i)),
                };
                (container_module(hir, container), owner)
            }
            BodyOwner::Static(id) => (hir.statics[id].module, None),
        };
        let generics = match generic_owner {
            Some(owner) => generics_of(hir, owner),
            None => Generics::default(),
        };
        let param_env = match generic_owner {
            Some(owner) => crate::traits::param_env(cx, owner),
            None => Vec::new(),
        };
        let reported_before = cx.diagnostics.len();
        FnCtxt {
            cx,
            body,
            module,
            generics,
            infer: InferCtxt::default(),
            results: TypeckResults::default(),
            ret_ty: None,
            breakables: Vec::new(),
            in_unsafe: false,
            diverges: false,
            int_literals: Vec::new(),
            float_literals: Vec::new(),
            deferred_negations: Vec::new(),
            reported_before,
            param_env,
            fulfillment: Fulfillment::default(),
        }
    }

    /// The trait solver, working on this body's inference variables.
    pub fn solver(&mut self) -> Solver<'_, 'a> {
        let crate_id = self.cx.hir.modules[self.module].krate;
        Solver {
            cx: self.cx,
            infer: &mut self.infer,
            param_env: &self.param_env,
            generics: &self.generics,
            crate_id,
            intercrate: false,
        }
    }

    /// Requires `predicate` to hold, for the code at `range`.
    pub fn register(&mut self, predicate: Predicate, range: TextRange) {
        self.fulfillment.register(Obligation {
            predicate,
            file: self.body.file,
            range,
            depth: 0,
        });
    }

    /// Requires `ty` to implement the lang item trait `lang`.
    pub fn require_lang(&mut self, ty: Ty, lang: &str, range: TextRange) {
        if let Some(predicate) = crate::traits::lang_predicate(self.cx, ty, lang) {
            self.register(predicate, range);
        }
    }

    /// `ty` with its associated types normalized, for the code at `range`
    /// (which then requires what that relies on).
    pub fn normalize(&mut self, ty: Ty, range: TextRange) -> Ty {
        let (ty, nested) = self.solver().normalize(ty, 0);
        for predicate in nested {
            self.register(predicate, range);
        }
        ty
    }

    /// Proves the obligations that can be proved with what is known now.
    pub fn select_obligations(&mut self) {
        let mut fulfillment = std::mem::take(&mut self.fulfillment);
        fulfillment.select_where_possible(&mut self.solver());
        self.fulfillment = fulfillment;
    }

    /// Fresh arguments for the generics of `owner`, whose bounds the code at
    /// `range` must then satisfy.
    pub fn instantiate(&mut self, owner: GenericOwner, range: TextRange) -> Substs {
        let substs = crate::traits::fresh_substs(self.cx, &mut self.infer, owner);
        self.register_predicates(owner, substs, range);
        substs
    }

    /// Requires the bounds of `owner` (and its parents) to hold for
    /// `substs`.
    pub fn register_predicates(&mut self, owner: GenericOwner, substs: Substs, range: TextRange) {
        for (predicate, _) in crate::traits::instantiate_predicates(self.cx, owner, substs) {
            self.register(predicate, range);
        }
    }

    /// Requires the bounds `owner` states itself to hold for `substs`: for
    /// an item of an impl whose own bounds were already required.
    pub fn register_own_predicates(
        &mut self,
        owner: GenericOwner,
        substs: Substs,
        range: TextRange,
    ) {
        for (predicate, _) in crate::traits::instantiate_own_predicates(self.cx, owner, substs) {
            self.register(predicate, range);
        }
    }

    /// Requires a type written in the body to be well-formed.
    pub fn register_wf(&mut self, ty: Ty, range: TextRange) {
        for predicate in crate::traits::wf_obligations(self.cx, ty) {
            self.register(predicate, range);
        }
    }

    pub fn error(&mut self, range: TextRange, code: Code, message: impl Into<String>) {
        self.cx
            .diagnostics
            .push(Diagnostic::new(self.body.file, range, code, message));
    }

    pub fn expr_range(&self, expr: ExprId) -> TextRange {
        self.body.expr_ranges.get(expr).copied().unwrap_or_default()
    }

    /// Where to report a value that does not coerce: a block's value is its
    /// last expression.
    fn coercion_range(&self, expr: ExprId) -> TextRange {
        match &self.body.exprs[expr] {
            bluing_hir::body::Expr::Block(block) => match block.tail {
                Some(tail) => self.coercion_range(tail),
                None => self.expr_range(expr),
            },
            _ => self.expr_range(expr),
        }
    }

    pub fn new_var(&mut self) -> Ty {
        self.infer.new_ty_var(&mut self.cx.interner)
    }

    pub fn shallow(&mut self, ty: Ty) -> Ty {
        self.infer.shallow_resolve(&mut self.cx.interner, ty)
    }

    /// `ty` as far as it is known, after proving what can be proved if it
    /// is still an unknown variable: as rustc does before it needs to know
    /// a type's structure.
    pub fn structurally_resolve(&mut self, ty: Ty) -> Ty {
        let ty = self.shallow(ty);
        if matches!(
            self.cx.interner.kind(ty),
            TyKind::Infer(bluing_ty::ty::InferTy::Ty(_))
        ) {
            self.select_obligations();
            return self.shallow(ty);
        }
        ty
    }

    /// Whether `ty` is a primitive type or one of the standard library's,
    /// whose methods and associated items the library is still missing many
    /// of until milestone 6.
    pub fn is_std_type(&mut self, ty: Ty) -> bool {
        match self.kind(ty) {
            TyKind::Adt(adt, _) => {
                let hir = self.cx.hir;
                let module = match adt {
                    bluing_ty::ty::AdtId::Struct(id) => hir.structs[id].module,
                    bluing_ty::ty::AdtId::Enum(id) => hir.enums[id].module,
                };
                self.cx.graph[hir.modules[module].krate].kind == bluing_hir::CrateKind::Library
            }
            TyKind::Param(_) | TyKind::Alias(_) | TyKind::Infer(_) | TyKind::Error => false,
            _ => true,
        }
    }

    pub fn kind(&mut self, ty: Ty) -> TyKind {
        let ty = self.shallow(ty);
        self.cx.interner.kind(ty).clone()
    }

    pub fn resolve(&mut self, ty: Ty) -> Ty {
        self.infer.resolve(&mut self.cx.interner, ty)
    }

    pub fn unify(&mut self, a: Ty, b: Ty) -> bool {
        self.infer.unify(&mut self.cx.interner, a, b).is_ok()
    }

    pub fn intern(&mut self, kind: TyKind) -> Ty {
        self.cx.interner.intern(kind)
    }

    /// `ty` printed for a diagnostic, with what inference knows filled in.
    pub fn display(&mut self, ty: Ty) -> String {
        let ty = self.resolve(ty);
        self.cx.display(ty, Some(&self.generics))
    }

    /// Requires `actual` to equal `expected`, reporting a mismatch at `range`.
    pub fn demand_eq(&mut self, range: TextRange, expected: Ty, actual: Ty) -> bool {
        if self.unify(expected, actual) {
            return true;
        }
        let message = format!(
            "mismatched types: expected `{}`, found `{}`",
            self.display(expected),
            self.display(actual)
        );
        self.error(range, Code::TypeMismatch, message);
        false
    }

    /// Converts the value of `expr`, of type `actual`, to `expected` at a
    /// coercion site. So far the only coercion is from `!` to any type;
    /// otherwise the types must be equal. Where one of the coercions of
    /// milestone 3d would apply, that is reported as not supported yet rather
    /// than as a mismatch.
    pub fn coerce(&mut self, expr: ExprId, actual: Ty, expected: Ty) -> bool {
        if matches!(self.kind(actual), TyKind::Never) {
            self.results
                .adjustments
                .entry(expr)
                .or_default()
                .never_to_any = true;
            return true;
        }
        if self.unify(expected, actual) {
            return true;
        }
        let range = self.coercion_range(expr);
        if let Some(what) = self.later_coercion(actual, expected, range) {
            let message = format!("{what} coercions are not supported yet");
            self.error(range, Code::NotYetSupported, message);
            return false;
        }
        self.demand_eq(range, expected, actual)
    }

    /// The kind of milestone 3d coercion that could convert `actual` to
    /// `expected`, if any.
    fn later_coercion(
        &mut self,
        actual: Ty,
        expected: Ty,
        range: TextRange,
    ) -> Option<&'static str> {
        use bluing_ty::ty::Mutability::{Mut, Not};
        let can_unify =
            |fcx: &mut Self, a: Ty, b: Ty| fcx.infer.can_unify(&mut fcx.cx.interner, a, b);
        match (self.kind(actual), self.kind(expected)) {
            (TyKind::Ref(_, a, from), TyKind::Ref(_, b, to)) => {
                let allowed = from == to || to == Not;
                if from == Mut && to == Not && can_unify(self, a, b) {
                    return Some("`&mut` to `&`");
                }
                match (self.kind(a), self.kind(b)) {
                    (TyKind::Array(x, _), TyKind::Slice(y)) if allowed && can_unify(self, x, y) => {
                        Some("unsizing")
                    }
                    // The pointee may dereference to the expected one.
                    (TyKind::Ref(..) | TyKind::Adt(..) | TyKind::Param(_), _) if allowed => {
                        Some("deref")
                    }
                    _ => None,
                }
            }
            (TyKind::Ref(_, a, from), TyKind::RawPtr(b, to))
                if (from == to || to == Not) && can_unify(self, a, b) =>
            {
                Some("reference-to-pointer")
            }
            (TyKind::RawPtr(a, Mut), TyKind::RawPtr(b, Not)) if can_unify(self, a, b) => {
                Some("pointer")
            }
            (TyKind::FnDef(callable, substs), TyKind::FnPtr(sig)) => {
                let (inputs, output) = self.callable_sig(callable, substs, range);
                let (ptr_inputs, ptr_output) = self.cx.interner.sig_parts(sig);
                let (ptr_inputs, ptr_output) = (ptr_inputs.to_vec(), ptr_output);
                let matches = inputs.len() == ptr_inputs.len()
                    && inputs
                        .iter()
                        .zip(&ptr_inputs)
                        .all(|(&a, &b)| can_unify(self, a, b))
                    && can_unify(self, output, ptr_output);
                matches.then_some("function item to function pointer")
            }
            _ => None,
        }
    }

    pub fn local_ty(&mut self, local: LocalId) -> Ty {
        match self.results.local_tys.get(local) {
            Some(&ty) => ty,
            // A local whose pattern failed to check.
            None => self.cx.interner.error(),
        }
    }

    /// A signature type as seen inside the body: its lifetimes are left for
    /// borrow checking.
    pub fn erase_regions(&mut self, ty: Ty) -> Ty {
        bluing_ty::fold::erase_regions(&mut self.cx.interner, ty)
    }
}

impl Expectation {
    pub fn ty(self) -> Option<Ty> {
        match self {
            Expectation::None => None,
            Expectation::Has(ty) => Some(ty),
        }
    }
}

fn container_module(hir: &bluing_hir::Hir, container: Container) -> ModuleId {
    match container {
        Container::Module(module) => module,
        Container::Trait(id) => hir.traits[id].module,
        Container::Impl(id) => hir.impls[id].module,
    }
}
