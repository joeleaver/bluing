//! Checking patterns against the type of the value they match, with
//! Rust 2024's default binding modes: a pattern that is not a binding,
//! wildcard, or-pattern or `&` pattern dereferences references implicitly,
//! and the bindings below it then bind by reference.

mod adt;
mod range;
mod slice;

use bluing_base::{Code, TextRange};
use bluing_hir::body::{BindingAnnotation, Expr, Literal, LocalId, Pat, PatId, PathExpr};
use bluing_ty::ty::{InferTy, Mutability, Region, Ty, TyKind, UintTy};

use crate::fn_ctxt::FnCtxt;
use crate::results::BindingMode;

impl FnCtxt<'_, '_> {
    pub fn pat_range(&self, pat: PatId) -> TextRange {
        self.body.pat_ranges.get(pat).copied().unwrap_or_default()
    }

    /// Checks the whole pattern of a `let`, parameter, match arm or `let`
    /// condition against the type of the value it matches.
    pub fn check_pat_top(&mut self, pat: PatId, expected: Ty) {
        self.check_pat(pat, expected, BindingMode::Move);
    }

    /// Checks `pat` against `expected`, where `mode` is the default binding
    /// mode: how a binding without `ref` binds.
    fn check_pat(&mut self, pat: PatId, expected: Ty, mode: BindingMode) {
        let body = self.body;
        let range = self.pat_range(pat);
        // A literal or path pattern has a type of its own, which decides
        // whether references are dereferenced to reach it.
        let own_ty = match &body.pats[pat] {
            Pat::Lit(expr) => Some(self.check_expr(*expr)),
            Pat::Path(expr) => Some(self.check_path_pat_expr(Some(pat), *expr)),
            _ => None,
        };
        let peels = match &body.pats[pat] {
            Pat::Missing | Pat::Wild | Pat::Bind { .. } | Pat::Or(_) | Pat::Ref { .. } => false,
            Pat::Lit(_) | Pat::Path(_) => {
                let ty = own_ty.expect("computed above");
                !matches!(self.kind(ty), TyKind::Ref(..))
            }
            Pat::Tuple { .. }
            | Pat::TupleStruct { .. }
            | Pat::Struct { .. }
            | Pat::Range { .. }
            | Pat::Slice { .. } => true,
        };
        let (expected, mode) = if peels {
            self.peel_refs(pat, expected, mode)
        } else {
            (expected, mode)
        };
        match &body.pats[pat] {
            Pat::Missing | Pat::Wild => {}
            Pat::Bind {
                local,
                annotation,
                subpat,
            } => self.check_binding(pat, *local, *annotation, *subpat, expected, mode),
            Pat::Tuple { elements, rest } => {
                self.check_tuple_pat(range, elements, *rest, expected, mode)
            }
            Pat::TupleStruct {
                path,
                elements,
                rest,
            } => self.check_tuple_struct_pat(pat, path, elements, *rest, expected, mode),
            Pat::Struct {
                path,
                fields,
                has_rest,
            } => self.check_struct_pat(pat, path, fields, *has_rest, expected, mode),
            Pat::Path(_) => {
                let ty = own_ty.expect("computed above");
                self.demand_eq(range, expected, ty);
            }
            Pat::Lit(expr) => {
                let mut ty = own_ty.expect("computed above");
                // A byte string literal can also match a slice, like an
                // array pattern.
                if let Expr::Literal(Literal::ByteStr(_)) = body.exprs[*expr]
                    && let TyKind::Ref(_, inner, _) = self.kind(expected)
                    && let TyKind::Slice(_) = self.kind(inner)
                {
                    let u8_ty = self.intern(TyKind::Uint(UintTy::U8));
                    let slice = self.intern(TyKind::Slice(u8_ty));
                    ty = self.intern(TyKind::Ref(Region::Static, slice, Mutability::Not));
                }
                self.demand_eq(range, expected, ty);
            }
            Pat::Range { start, end, .. } => {
                for bound in [start, end].into_iter().flatten() {
                    let ty = match body.exprs[*bound] {
                        Expr::Path(PathExpr::Item(_)) => self.check_path_pat_expr(None, *bound),
                        _ => self.check_expr(*bound),
                    };
                    let range = self.expr_range(*bound);
                    self.demand_eq(range, expected, ty);
                }
            }
            Pat::Ref {
                mutable,
                pat: inner,
            } => self.check_ref_pat(range, *mutable, *inner, expected, mode),
            Pat::Slice {
                prefix,
                rest,
                suffix,
            } => self.check_slice_pat(range, prefix, *rest, suffix, expected, mode),
            Pat::Or(alternatives) => {
                for &alternative in alternatives {
                    self.check_pat(alternative, expected, mode);
                }
            }
        }
        // A pattern the parser could not read has the error type, as
        // rustc's `PatKind::Err`, so its body is tainted.
        let ty = match body.pats[pat] {
            Pat::Missing => self.cx.interner.error(),
            _ => expected,
        };
        self.results.pat_tys.insert(pat, ty);
    }

    /// Dereferences the references `expected` is, updating the default
    /// binding mode: below `&`, bindings bind by shared reference; below
    /// `&mut`, by mutable reference unless already by shared reference.
    fn peel_refs(
        &mut self,
        pat: PatId,
        mut expected: Ty,
        mut mode: BindingMode,
    ) -> (Ty, BindingMode) {
        let mut adjustments = Vec::new();
        while let TyKind::Ref(_, inner, mutability) = self.kind(expected) {
            adjustments.push(expected);
            mode = match mode {
                BindingMode::Ref(Mutability::Not) => BindingMode::Ref(Mutability::Not),
                BindingMode::Move | BindingMode::Ref(Mutability::Mut) => {
                    BindingMode::Ref(mutability)
                }
            };
            expected = inner;
        }
        if !adjustments.is_empty() {
            self.results.pat_adjustments.insert(pat, adjustments);
        }
        (expected, mode)
    }

    fn check_binding(
        &mut self,
        pat: PatId,
        local: LocalId,
        annotation: BindingAnnotation,
        subpat: Option<PatId>,
        expected: Ty,
        mode: BindingMode,
    ) {
        let range = self.pat_range(pat);
        // Rust 2024 reserves `mut` and `ref` where the default binding mode
        // is by reference.
        let binding_mode = match (annotation.by_ref, mode) {
            (false, BindingMode::Move) => BindingMode::Move,
            (false, mode) if !annotation.mutable => mode,
            (false, _) => {
                let message = "cannot mutably bind by value within an implicitly-borrowing pattern; remove `mut` or write the reference patterns (`&`) explicitly";
                self.error(range, Code::Pattern, message);
                BindingMode::Move
            }
            (true, mode) => {
                if mode != BindingMode::Move {
                    let message = "cannot explicitly borrow within an implicitly-borrowing pattern; remove `ref` or write the reference patterns (`&`) explicitly";
                    self.error(range, Code::Pattern, message);
                }
                let mutability = if annotation.mutable {
                    Mutability::Mut
                } else {
                    Mutability::Not
                };
                BindingMode::Ref(mutability)
            }
        };
        self.results.binding_modes.insert(pat, binding_mode);
        let local_ty = match binding_mode {
            BindingMode::Move => {
                self.require_sized(range, expected);
                expected
            }
            BindingMode::Ref(mutability) => {
                let region = self.infer.new_region();
                self.intern(TyKind::Ref(region, expected, mutability))
            }
        };
        match self.results.local_tys.get(local) {
            // A later alternative of an or-pattern binds the same local.
            Some(&first) => {
                self.demand_eq(range, first, local_ty);
            }
            None => {
                self.results.local_tys.insert(local, local_ty);
            }
        }
        if let Some(subpat) = subpat {
            self.check_pat(subpat, expected, mode);
        }
    }

    fn check_tuple_pat(
        &mut self,
        range: TextRange,
        elements: &[PatId],
        rest: Option<usize>,
        expected: Ty,
        mode: BindingMode,
    ) {
        let error = self.cx.interner.error();
        let element_tys = match self.kind(expected) {
            TyKind::Tuple(list) => {
                let tys = self.cx.interner.tys(list).to_vec();
                let fits = match rest {
                    None => tys.len() == elements.len(),
                    Some(_) => elements.len() <= tys.len(),
                };
                if fits {
                    tys
                } else {
                    self.tuple_mismatch(range, expected, elements.len());
                    vec![error; tys.len().max(elements.len())]
                }
            }
            TyKind::Infer(InferTy::Ty(_)) if rest.is_none() => {
                let vars: Vec<Ty> = elements.iter().map(|_| self.new_var()).collect();
                let list = self.cx.interner.ty_list(vars.clone());
                let tuple = self.intern(TyKind::Tuple(list));
                self.unify(expected, tuple);
                vars
            }
            TyKind::Infer(InferTy::Ty(_)) => {
                let message = "type annotations needed: the number of elements of this tuple is not known here";
                self.error(range, Code::Inference, message);
                vec![error; elements.len()]
            }
            TyKind::Error => vec![error; elements.len()],
            _ => {
                self.tuple_mismatch(range, expected, elements.len());
                vec![error; elements.len()]
            }
        };
        for (index, ty) in spread(elements.len(), rest, element_tys.len())
            .map(|index| element_tys.get(index).copied().unwrap_or(error))
            .enumerate()
        {
            self.check_pat(elements[index], ty, mode);
        }
    }

    fn tuple_mismatch(&mut self, range: TextRange, expected: Ty, count: usize) {
        let message = format!(
            "mismatched types: expected `{}`, found a tuple with {count} element{}",
            self.display(expected),
            if count == 1 { "" } else { "s" }
        );
        self.error(range, Code::TypeMismatch, message);
    }

    fn check_ref_pat(
        &mut self,
        range: TextRange,
        mutable: bool,
        inner: PatId,
        expected: Ty,
        mode: BindingMode,
    ) {
        if mode != BindingMode::Move {
            let message = "cannot explicitly dereference within an implicitly-borrowing pattern; write the outer reference patterns (`&`) explicitly too";
            self.error(range, Code::Pattern, message);
        }
        let mutability = if mutable {
            Mutability::Mut
        } else {
            Mutability::Not
        };
        let inner_ty = match self.kind(expected) {
            TyKind::Ref(_, pointee, found) if found == mutability => pointee,
            TyKind::Infer(InferTy::Ty(_)) => {
                let pointee = self.new_var();
                let region = self.infer.new_region();
                let reference = self.intern(TyKind::Ref(region, pointee, mutability));
                self.unify(expected, reference);
                pointee
            }
            TyKind::Error => expected,
            _ => {
                let message = format!(
                    "mismatched types: expected `{}`, found `{}_`",
                    self.display(expected),
                    if mutable { "&mut " } else { "&" }
                );
                self.error(range, Code::TypeMismatch, message);
                self.cx.interner.error()
            }
        };
        self.check_pat(inner, inner_ty, BindingMode::Move);
    }

    /// Requires a bound or passed value to have a size known at compile
    /// time.
    pub fn require_sized(&mut self, range: TextRange, ty: Ty) {
        self.require_lang(ty, "sized", range);
    }
}

/// For each of `count` element patterns with `..` at `rest`, the index of
/// the element of a `len`-element tuple it matches.
pub fn spread(count: usize, rest: Option<usize>, len: usize) -> impl Iterator<Item = usize> {
    (0..count).map(move |index| match rest {
        Some(rest) if index >= rest => len.saturating_sub(count - index),
        _ => index,
    })
}
