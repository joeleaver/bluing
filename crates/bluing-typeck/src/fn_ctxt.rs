//! The state of checking one body, and the helpers every part of the checker
//! shares: errors, unification, coercion and expectations.

use bluing_base::lint::Lint;
use bluing_base::{Code, Diagnostic, TextRange};
use bluing_hir::body::{Body, BreakTarget, ExprId, LocalId};
use bluing_hir::{GenericOwner, ModuleId};
use bluing_ty::generics::{Generics, generics_of};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{Substs, Ty, TyKind};
use bluing_ty::{ConstEval, TyCx};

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
    /// The value will be coerced to this type.
    Has(Ty),
    /// The value will be borrowed and the reference coerced to one to this
    /// unsized type (`&[1, 2]` where `&[u8]` is expected): only a hint, for
    /// array elements and literals.
    RvalueLikeUnsized(Ty),
    /// The value will be cast to this type with `as`: only a hint, for
    /// literals.
    CastableTo(Ty),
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
    /// Evaluates the anonymous constants in the body's types.
    pub consts: &'cx mut dyn ConstEval,
    pub body: &'cx Body,
    /// The module the body is in, for visibility.
    pub module: ModuleId,
    pub generics: Generics,
    pub infer: InferCtxt,
    pub results: TypeckResults,
    /// The function's return type; `None` in a constant's initializer.
    pub ret_ty: Option<Ty>,
    /// The values the function returns (its `return`s, then its body's
    /// value), coerced to the return type together, as rustc does.
    pub ret_coercion: Option<crate::coerce::CoerceMany>,
    /// Whether the coercion being tried finds the least upper bound of two
    /// values' types (rustc's `use_lub`): of the branches of an `if` or
    /// `match` after the first.
    pub coerce_lub: bool,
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
    /// Type variables a value of type `!` was coerced to.
    pub diverging_vars: Vec<Ty>,
    /// The `as` casts of the body, checked once inference is done.
    pub deferred_casts: Vec<crate::cast::DeferredCast>,
    /// How many diagnostics there were before this body, to tell whether
    /// it has errors.
    pub reported_before: usize,
    /// The where clauses that hold in the body.
    pub param_env: Vec<Predicate>,
    /// Trait obligations still to prove.
    pub fulfillment: Fulfillment,
}

impl<'cx, 'a> FnCtxt<'cx, 'a> {
    pub fn new(cx: &'cx mut TyCx<'a>, consts: &'cx mut dyn ConstEval, body: &'cx Body) -> Self {
        let hir = cx.hir;
        let (module, generic_owner) = crate::facts::body_context(cx, body.owner);
        let generics = match generic_owner {
            Some(owner) => generics_of(hir, owner),
            None => Generics::default(),
        };
        let param_env = match generic_owner {
            Some(owner) => crate::traits::param_env_with_regions(cx, owner),
            None => Vec::new(),
        };
        let reported_before = cx.diagnostics.len();
        FnCtxt {
            cx,
            consts,
            body,
            module,
            generics,
            infer: InferCtxt::default(),
            results: TypeckResults::default(),
            ret_ty: None,
            ret_coercion: None,
            coerce_lub: false,
            breakables: Vec::new(),
            in_unsafe: false,
            diverges: false,
            int_literals: Vec::new(),
            float_literals: Vec::new(),
            deferred_negations: Vec::new(),
            diverging_vars: Vec::new(),
            deferred_casts: Vec::new(),
            reported_before,
            param_env,
            fulfillment: Fulfillment::default(),
        }
    }

    /// Whether checking the body reported errors other than lints (or errors of the bodies
    /// evaluating its constants checked, which make its types errors), or
    /// left types that are errors.
    pub fn has_errors(&self) -> bool {
        // Lints aside, as rustc's `err_count_excluding_lint_errs`.
        let reported = self.cx.diagnostics[self.reported_before..]
            .iter()
            .any(|d| d.is_error() && d.lint.is_none());
        let results = &self.results;
        let tys = (results.expr_tys.values())
            .chain(results.pat_tys.values())
            .chain(results.local_tys.values());
        reported
            || tys
                .copied()
                .any(|ty| crate::traits::references_error(self.cx, ty))
    }

    /// The trait solver, working on this body's inference variables.
    pub fn solver(&mut self) -> Solver<'_, 'a> {
        let crate_id = self.cx.hir.modules[self.module].krate;
        Solver {
            cx: self.cx,
            consts: self.consts,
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
        for (predicate, _) in
            crate::traits::instantiate_predicates_with_regions(self.cx, owner, substs)
        {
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
        for (predicate, _) in
            crate::traits::instantiate_own_predicates_with_regions(self.cx, owner, substs)
        {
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

    /// What `lint` reports at `range`; its level there decides how.
    pub fn lint(&mut self, range: TextRange, lint: Lint, message: impl Into<String>) {
        self.cx
            .diagnostics
            .push(Diagnostic::lint(self.body.file, range, lint, message));
    }

    pub fn expr_range(&self, expr: ExprId) -> TextRange {
        self.body.expr_ranges.get(expr).copied().unwrap_or_default()
    }

    /// Where to report a value that does not coerce: a block's value is its
    /// last expression.
    pub fn coercion_range(&self, expr: ExprId) -> TextRange {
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
        self.report_mismatch(range, expected, actual);
        false
    }

    /// Reports that a value of `actual` is not one of `expected` (E0308).
    pub fn report_mismatch(&mut self, range: TextRange, expected: Ty, actual: Ty) {
        let message = format!(
            "mismatched types: expected `{}`, found `{}`",
            self.display(expected),
            self.display(actual)
        );
        self.error(range, Code::TypeMismatch, message);
    }

    /// The expectation for each branch of an `if` or `match`: an expected
    /// type not known yet gives none.
    pub fn adjust_for_branches(&mut self, expected: Expectation) -> Expectation {
        match expected {
            Expectation::Has(ty) => {
                let ty = self.structurally_resolve(ty);
                match self.kind(ty) {
                    TyKind::Infer(bluing_ty::ty::InferTy::Ty(_)) => Expectation::None,
                    _ => Expectation::Has(ty),
                }
            }
            other => other,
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
    /// The type the value will be coerced to, if the context says.
    pub fn only_has_type(self) -> Option<Ty> {
        match self {
            Expectation::Has(ty) => Some(ty),
            Expectation::None | Expectation::RvalueLikeUnsized(_) | Expectation::CastableTo(_) => {
                None
            }
        }
    }

    /// The type the context suggests, as a hint.
    pub fn hint(self) -> Option<Ty> {
        match self {
            Expectation::Has(ty)
            | Expectation::RvalueLikeUnsized(ty)
            | Expectation::CastableTo(ty) => Some(ty),
            Expectation::None => None,
        }
    }
}
