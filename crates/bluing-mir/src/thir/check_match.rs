//! Exhaustiveness and refutability checking on THIR, as rustc's
//! `check_match`: a `match` must cover every value of its scrutinee, and
//! the patterns of `let` statements and parameters must match every value.
//! Every pattern is also checked for bindings named like unit variants
//! (`bindings_with_variant_name`). rustc's warnings about patterns
//! (`unreachable_patterns`, `irrefutable_let_patterns`) are not reported
//! yet, so patterns of `if let`, `while let` and `let ... else` are only
//! checked for those bindings.

use bluing_base::lint::Lint;
use bluing_base::{Code, Diagnostic};
use bluing_hir::body::Body as HirBody;
use bluing_hir::hir::Fields;
use bluing_ty::ty::{AdtId, TyKind};

use super::visit::{self, Visitor};
use super::{ArmId, BindingMode, Expr, ExprId, ExprKind, Pat, PatKind, Stmt, Thir};
use crate::pattern_analysis::{DeconPat, PatCx, Place};

/// Checks the matches and patterns of a body's THIR, reporting into
/// `diagnostics`; `false` when a pattern has an error (reported when THIR
/// was built) or does not cover what it must, so MIR is not built.
pub fn check_match(
    pcx: &mut PatCx<'_, '_>,
    body: &HirBody,
    thir: &Thir,
    root: ExprId,
    diagnostics: &mut Vec<Diagnostic>,
) -> bool {
    let mut visitor = MatchVisitor {
        pcx,
        body,
        thir,
        diagnostics,
        ok: true,
    };
    visitor.visit_expr(&thir.exprs[root]);
    for param in &thir.params {
        if let Some(pat) = &param.pat {
            visitor.check_binding_is_irrefutable(pat, "function argument", None);
        }
    }
    visitor.ok
}

struct MatchVisitor<'p, 'a, 'cx> {
    pcx: &'p mut PatCx<'a, 'cx>,
    body: &'p HirBody,
    thir: &'p Thir,
    diagnostics: &'p mut Vec<Diagnostic>,
    /// Whether no error was found yet.
    ok: bool,
}

impl<'p> Visitor<'p> for MatchVisitor<'p, '_, '_> {
    fn thir(&self) -> &'p Thir {
        self.thir
    }

    fn visit_expr(&mut self, expr: &'p Expr) {
        match &expr.kind {
            ExprKind::Match { scrutinee, arms } => self.check_match(*scrutinee, arms),
            ExprKind::Let { pat, .. } => {
                self.lower_pattern(pat);
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &'p Stmt) {
        if let Stmt::Let {
            pattern,
            initializer,
            else_block,
            from_assignment,
            ..
        } = stmt
        {
            if else_block.is_some() {
                self.lower_pattern(pattern);
            } else {
                let origin = match from_assignment {
                    true => "assignment",
                    false => "local binding",
                };
                let scrutinee = initializer.map(|init| &self.thir.exprs[init]);
                self.check_binding_is_irrefutable(pattern, origin, scrutinee);
            }
        }
        visit::walk_stmt(self, stmt);
    }
}

impl MatchVisitor<'_, '_, '_> {
    /// Takes `pat` apart after checking it for things unrelated to
    /// exhaustiveness; `None` if it has an error.
    fn lower_pattern(&mut self, pat: &Pat) -> Option<DeconPat> {
        if has_error(pat) {
            self.ok = false;
            return None;
        }
        self.check_bindings_named_like_variants(pat);
        Some(self.pcx.lower_pat(pat))
    }

    fn check_match(&mut self, scrutinee: ExprId, arms: &[ArmId]) {
        let scrutinee = &self.thir.exprs[scrutinee];
        let mut rows = Vec::new();
        for &arm in arms {
            let arm = &self.thir.arms[arm];
            let Some(pat) = self.lower_pattern(&arm.pattern) else {
                return;
            };
            // Arms with guards may not match, so they cover nothing.
            if arm.guard.is_none() {
                rows.push(pat);
            }
        }
        let place = Place {
            ty: scrutinee.ty,
            valid: self.is_known_valid_scrutinee(scrutinee),
            is_scrutinee: true,
        };
        let rows: Vec<&DeconPat> = rows.iter().collect();
        let witnesses = self.pcx.witnesses(&rows, place);
        if witnesses.is_empty() {
            return;
        }
        let message = if arms.is_empty() {
            format!(
                "non-exhaustive patterns: type `{}` is non-empty",
                self.pcx.display(scrutinee.ty)
            )
        } else {
            format!(
                "non-exhaustive patterns: {} not covered",
                self.pcx.witness_list(&witnesses)
            )
        };
        self.error(scrutinee.range, message);
    }

    /// Checks that `pat` matches every value of its type, in the place
    /// `scrutinee` denotes (if it is known).
    fn check_binding_is_irrefutable(&mut self, pat: &Pat, origin: &str, scrutinee: Option<&Expr>) {
        let Some(lowered) = self.lower_pattern(pat) else {
            return;
        };
        // A parameter or `let x;` without a value is valid.
        let valid = scrutinee.is_none_or(|scrutinee| self.is_known_valid_scrutinee(scrutinee));
        let place = Place {
            ty: pat.ty,
            valid,
            is_scrutinee: true,
        };
        let witnesses = self.pcx.witnesses(&[&lowered], place);
        if witnesses.is_empty() {
            return;
        }
        let message = format!(
            "refutable pattern in {origin}: {} not covered",
            self.pcx.witness_list(&witnesses)
        );
        self.error(pat.range, message);
    }

    fn error(&mut self, range: bluing_base::TextRange, message: String) {
        let diagnostic = Diagnostic::new(self.body.file, range, Code::NonExhaustive, message);
        self.diagnostics.push(diagnostic);
        self.ok = false;
    }

    /// Whether the place `scrutinee` denotes is known to hold a valid value.
    /// A place behind a reference or pointer (or a static, which is one) may
    /// not, so empty types there still need arms; values always are.
    fn is_known_valid_scrutinee(&self, scrutinee: &Expr) -> bool {
        let valid = |id: ExprId| self.is_known_valid_scrutinee(&self.thir.exprs[id]);
        match &scrutinee.kind {
            ExprKind::Deref { .. } => false,
            ExprKind::Field { lhs, .. } | ExprKind::Index { lhs, .. } => valid(*lhs),
            ExprKind::Scope { value, .. } => valid(*value),
            ExprKind::NeverToAny { source }
            | ExprKind::Cast { source }
            | ExprKind::Use { source }
            | ExprKind::PointerCoercion { source, .. } => valid(*source),
            _ => true,
        }
    }

    /// A binding by value, not `mut`, named like a unit variant of the enum
    /// it matches, where the variant was probably meant (rustc's
    /// `bindings_with_variant_name`, E0170), anywhere in `pat`.
    fn check_bindings_named_like_variants(&mut self, pat: &Pat) {
        if let PatKind::Binding {
            local,
            mode: BindingMode::Move,
            mutable: false,
            subpattern: None,
            ..
        } = &pat.kind
        {
            let hir = self.pcx.cx.hir;
            let mut ty = pat.ty;
            while let TyKind::Ref(_, pointee, _) = self.pcx.cx.interner.kind(ty) {
                ty = *pointee;
            }
            if let TyKind::Adt(AdtId::Enum(id), _) = self.pcx.cx.interner.kind(ty) {
                let name = &self.body.locals[*local].name;
                let named_like_unit_variant = hir.enums[*id].variants.iter().any(|&variant| {
                    let variant = &hir.variants[variant];
                    variant.name == *name && matches!(variant.fields, Fields::Unit)
                });
                if named_like_unit_variant {
                    let message = format!(
                        "pattern binding `{name}` is named the same as one of the variants of the type `{}`",
                        hir.enums[*id].name
                    );
                    let lint = Lint::BindingsWithVariantName;
                    let diagnostic = Diagnostic::lint(self.body.file, pat.range, lint, message);
                    self.diagnostics.push(diagnostic);
                }
            }
        }
        for_each_subpattern(pat, |sub| self.check_bindings_named_like_variants(sub));
    }
}

/// Whether `pat` or a pattern in it is [`PatKind::Error`].
pub(crate) fn has_error(pat: &Pat) -> bool {
    let mut found = matches!(pat.kind, PatKind::Error);
    for_each_subpattern(pat, |sub| found |= has_error(sub));
    found
}

/// Calls `f` on each pattern directly inside `pat`.
fn for_each_subpattern(pat: &Pat, mut f: impl FnMut(&Pat)) {
    match &pat.kind {
        PatKind::Wild | PatKind::Constant { .. } | PatKind::Range { .. } | PatKind::Error => {}
        PatKind::Binding { subpattern, .. } => subpattern.iter().for_each(|sub| f(sub)),
        PatKind::Variant { subpatterns, .. } | PatKind::Leaf { subpatterns } => {
            subpatterns.iter().for_each(|field| f(&field.pattern));
        }
        PatKind::Deref { subpattern } => f(subpattern),
        PatKind::Slice {
            prefix,
            slice,
            suffix,
        }
        | PatKind::Array {
            prefix,
            slice,
            suffix,
        } => prefix
            .iter()
            .chain(slice.as_deref())
            .chain(suffix)
            .for_each(f),
        PatKind::Or { pats } => pats.iter().for_each(f),
    }
}
