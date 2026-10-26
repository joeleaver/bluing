//! What constant contexts (constants, statics and `const fn` bodies) may
//! not do, as rustc's const checking rejects it whether or not the code
//! runs: call functions that are not `const fn` (every trait method, so
//! every overloaded operator and `Deref`), call function pointers, compare
//! pointers or cast them to integers.
//!
//! Dropping a value whose destructor may not be `const` (of a type
//! parameter, so far) is also an error, but whether a value is dropped
//! needs move analysis (milestone 5): a constant context with values of
//! such types is reported as not supported yet.

use bluing_base::{Code, TextRange};
use bluing_hir::body::{BinaryOp, BodyOwner, Expr, ExprId, UnaryOp};
use bluing_hir::hir::Container;
use bluing_hir::resolve::FieldOwner;
use bluing_hir::{FnId, Name};
use bluing_ty::ty::{AdtId, CallableId, Const, Ty, TyKind};

use crate::fn_ctxt::FnCtxt;
use crate::results::{CastKind, DerefStep};

/// How many levels of types [`FnCtxt::needs_drop`] looks through.
const DROP_DEPTH: usize = 64;

impl FnCtxt<'_, '_> {
    /// Checks the body if it is a constant context.
    pub fn check_const_context(&mut self) {
        let Some(context) = self.const_context() else {
            return;
        };
        let body = self.body;
        for (expr, kind) in body.exprs.iter() {
            let range = self.expr_range(expr);
            // A coerced block is reported at its value.
            let coercion_range = self.coercion_range(expr);
            self.check_const_derefs(expr, coercion_range, context);
            match kind {
                Expr::Call { callee, .. } => {
                    let Some(&callee_ty) = self.results.expr_tys.get(*callee) else {
                        continue;
                    };
                    match self.cx.interner.kind(callee_ty).clone() {
                        TyKind::FnDef(CallableId::Fn(id), _) => {
                            self.check_const_fn_call(id, range, context);
                        }
                        TyKind::FnPtr(_) => {
                            let message =
                                format!("function pointer calls are not allowed in {context}");
                            self.error(range, Code::NonConst, message);
                        }
                        _ => {}
                    }
                }
                Expr::MethodCall { .. } => {
                    if let Some(&method) = self.results.method_calls.get(expr) {
                        self.check_const_fn_call(method, range, context);
                    }
                }
                Expr::Unary {
                    op: UnaryOp::Deref,
                    expr: operand,
                } if self.results.overloaded.contains_idx(expr) => {
                    let ty = self.results.expr_tys[*operand];
                    self.report_const_deref(ty, range, context);
                }
                Expr::Binary {
                    op: BinaryOp::Cmp(_),
                    lhs,
                    ..
                } if !self.results.overloaded.contains_idx(expr) => {
                    let lhs_ty = self.results.expr_tys[*lhs];
                    if matches!(
                        self.cx.interner.kind(lhs_ty),
                        TyKind::RawPtr(..) | TyKind::FnPtr(_)
                    ) {
                        let message = "pointers cannot be reliably compared during const eval";
                        self.error(range, Code::NonConst, message);
                    }
                }
                Expr::Cast { .. } => {
                    if let Some(CastKind::PtrAddr | CastKind::FnPtrAddr) =
                        self.results.casts.get(expr)
                    {
                        let message = "pointers cannot be cast to integers during const eval";
                        self.error(range, Code::NonConst, message);
                    }
                }
                _ => {
                    if self.results.overloaded.contains_idx(expr) {
                        let message = format!("cannot call non-const operator in {context}");
                        self.error(range, Code::NonConst, message);
                    }
                }
            }
        }
        self.check_const_drops(context);
    }

    /// "constants", "statics" or "constant functions", if the body is one.
    fn const_context(&self) -> Option<&'static str> {
        match self.body.owner {
            BodyOwner::Const(_) => Some("constants"),
            BodyOwner::Static(_) => Some("statics"),
            BodyOwner::Fn(id) => self.cx.hir.functions[id]
                .is_const
                .then_some("constant functions"),
        }
    }

    fn check_const_fn_call(&mut self, id: FnId, range: TextRange, context: &str) {
        let function = &self.cx.hir.functions[id];
        let name = function.name.clone();
        let message = match function.container {
            Container::Trait(_) => trait_call(&name, context),
            Container::Impl(impl_id) if self.cx.hir.impls[impl_id].trait_ref.is_some() => {
                trait_call(&name, context)
            }
            _ if function.is_const => return,
            _ if function.self_param.is_some() => {
                format!("cannot call non-const method `{name}` in {context}")
            }
            _ => format!("cannot call non-const function `{name}` in {context}"),
        };
        self.error(range, Code::NonConst, message);
    }

    /// Dereferences through `Deref` among `expr`'s adjustments.
    fn check_const_derefs(&mut self, expr: ExprId, range: TextRange, context: &str) {
        let Some(adjustment) = self.results.adjustments.get(expr) else {
            return;
        };
        let derefs = adjustment.derefs.clone();
        let Some(&(mut ty)) = self.results.expr_tys.get(expr) else {
            return;
        };
        for step in derefs {
            match step {
                DerefStep::Builtin => match self.cx.interner.kind(ty) {
                    TyKind::Ref(_, pointee, _) | TyKind::RawPtr(pointee, _) => ty = *pointee,
                    _ => return,
                },
                DerefStep::Overloaded(_) => {
                    self.report_const_deref(ty, range, context);
                    return;
                }
            }
        }
    }

    fn report_const_deref(&mut self, ty: Ty, range: TextRange, context: &str) {
        let message = format!(
            "cannot perform non-const deref coercion on `{}` in {context}",
            self.display(ty)
        );
        self.error(range, Code::NonConst, message);
    }

    /// Reports, once, a value whose type may need dropping.
    fn check_const_drops(&mut self, context: &str) {
        let body = self.body;
        let mut values: Vec<(TextRange, Ty)> = Vec::new();
        for (expr, &ty) in self.results.expr_tys.iter() {
            values.push((self.expr_range(expr), ty));
        }
        for (pat, &ty) in self.results.pat_tys.iter() {
            let range = body.pat_ranges.get(pat).copied().unwrap_or_default();
            values.push((range, ty));
        }
        values.sort_by_key(|(range, _)| (range.start(), range.end()));
        for (range, ty) in values {
            if self.needs_drop(ty, 0) {
                let message = format!(
                    "a value of type `{}` in {context} may be dropped, and checking whether it \
                     is needs move analysis, which is not supported yet",
                    self.display(ty)
                );
                self.error(range, Code::NotYetSupported, message);
                return;
            }
        }
    }

    /// Whether dropping a value of `ty` may run a destructor: so far only
    /// type parameters and associated types can have one, as `std` has no
    /// `Drop` yet.
    fn needs_drop(&mut self, ty: Ty, depth: usize) -> bool {
        if depth > DROP_DEPTH {
            return false;
        }
        let is_copy = crate::traits::lang_predicate(self.cx, ty, "copy")
            .is_some_and(|predicate| self.solver().holds(predicate));
        if is_copy {
            return false;
        }
        match self.cx.interner.kind(ty).clone() {
            TyKind::Param(_) | TyKind::Alias(_) => true,
            TyKind::Adt(adt, substs) => {
                let owners: Vec<FieldOwner> = match adt {
                    AdtId::Struct(id) => vec![FieldOwner::Struct(id)],
                    AdtId::Enum(id) => self.cx.hir.enums[id]
                        .variants
                        .iter()
                        .map(|&variant| FieldOwner::Variant(variant))
                        .collect(),
                };
                owners.into_iter().any(|owner| {
                    let fields = self.cx.items.fields[&owner].clone();
                    fields.into_iter().any(|field| {
                        let field = bluing_ty::fold::subst(&mut self.cx.interner, field, substs);
                        let field = self.erase_regions(field);
                        let field = self.solver().normalize(field, 0).0;
                        self.needs_drop(field, depth + 1)
                    })
                })
            }
            TyKind::Tuple(list) => {
                let tys = self.cx.interner.tys(list).to_vec();
                tys.into_iter().any(|ty| self.needs_drop(ty, depth + 1))
            }
            TyKind::Array(_, Const::Value(0)) => false,
            TyKind::Array(element, _) | TyKind::Slice(element) => {
                self.needs_drop(element, depth + 1)
            }
            _ => false,
        }
    }
}

fn trait_call(name: &Name, context: &str) -> String {
    format!(
        "cannot call non-const associated function `{name}` in {context}: functions of traits \
         are never `const`"
    )
}
