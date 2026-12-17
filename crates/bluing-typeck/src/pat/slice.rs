//! Slice patterns, which match arrays and slices.

use bluing_base::{Code, TextRange};
use bluing_hir::body::PatId;
use bluing_ty::ty::{Const, InferTy, Ty, TyKind};

use crate::fn_ctxt::FnCtxt;
use crate::results::BindingMode;

impl FnCtxt<'_, '_> {
    pub(super) fn check_slice_pat(
        &mut self,
        range: TextRange,
        prefix: &[PatId],
        rest: Option<PatId>,
        suffix: &[PatId],
        expected: Ty,
        mode: BindingMode,
    ) {
        let error = self.cx.interner.error();
        let count = prefix.len() + suffix.len();
        // The type of each element, and of the part `..` matches.
        let (element, rest_ty) = match self.kind(expected) {
            TyKind::Array(element, Const::Value(len)) => {
                let len_text = len.to_string();
                match (rest, u128::try_from(count).ok()) {
                    (None, Some(count)) if count == len => (element, error),
                    (Some(_), Some(count)) if count <= len => {
                        let rest_ty =
                            self.intern(TyKind::Array(element, Const::Value(len - count)));
                        (element, rest_ty)
                    }
                    _ => {
                        let message = format!(
                            "pattern requires {}{count} element{} but array has {len_text}",
                            if rest.is_some() { "at least " } else { "" },
                            if count == 1 { "" } else { "s" },
                        );
                        self.error(range, Code::Pattern, message);
                        (element, error)
                    }
                }
            }
            TyKind::Array(element, Const::Error) => (element, error),
            TyKind::Array(element, _) => {
                let message = "cannot pattern-match on an array without a fixed length";
                self.error(range, Code::Pattern, message);
                (element, error)
            }
            TyKind::Slice(element) => (element, expected),
            TyKind::Infer(InferTy::Ty(_)) => {
                let message = "type annotations needed: the type matched by this slice pattern is not known here";
                self.error(range, Code::Inference, message);
                (error, error)
            }
            TyKind::Error => (error, error),
            _ => {
                let message = format!(
                    "expected an array or slice, found `{}`",
                    self.display(expected)
                );
                self.error(range, Code::TypeMismatch, message);
                (error, error)
            }
        };
        for &pat in prefix.iter().chain(suffix) {
            self.check_pat(pat, element, mode);
        }
        if let Some(rest) = rest {
            self.check_pat(rest, rest_ty, mode);
        }
    }
}
