//! Enum discriminants: written ones are `isize` literals (anything else
//! needs constant evaluation), the others count up from the previous one,
//! and no two variants share one.

use bluing_base::{Code, FileId, TextRange};
use bluing_hir::EnumId;
use bluing_hir::body::{IntSuffix, Literal, LiteralError, lower_literal};
use bluing_hir::hir::{ConstExprPtr, Fields};
use bluing_hir::ra_ap_syntax::{AstNode, ast};

use crate::TyCx;

impl TyCx<'_> {
    pub(crate) fn check_discriminants(&mut self, id: EnumId) {
        let hir = self.hir;
        let e = &hir.enums[id];
        let has_fields = e
            .variants
            .iter()
            .any(|&variant| !matches!(hir.variants[variant].fields, Fields::Unit));
        let mut next = Next::Value(0);
        let mut seen: Vec<i128> = Vec::new();
        for &variant in &e.variants {
            let v = &hir.variants[variant];
            let value = match &v.discriminant {
                Some(expr) => {
                    if has_fields {
                        let message = "explicit discriminants on enums with fields need `#[repr(inttype)]`, which Bluing does not support";
                        self.error(v.loc.file, v.loc.range, Code::Unsupported, message);
                    }
                    self.discriminant_value(expr)
                }
                None => match next {
                    Next::Value(value) => Some(value),
                    Next::Unknown => None,
                    Next::Overflowed => {
                        let message =
                            "enum discriminant overflowed: the previous variant's is `isize::MAX`";
                        self.error(v.loc.file, v.loc.range, Code::Overflow, message);
                        None
                    }
                },
            };
            next = match value {
                Some(value) => {
                    if seen.contains(&value) {
                        let message =
                            format!("discriminant value `{value}` assigned more than once");
                        self.error(v.loc.file, v.loc.range, Code::Duplicate, message);
                    }
                    seen.push(value);
                    self.items.discriminants.insert(variant, value);
                    if value == isize_max() {
                        Next::Overflowed
                    } else {
                        Next::Value(value + 1)
                    }
                }
                None => Next::Unknown,
            };
        }
    }

    /// The value of a written discriminant, or `None` after reporting an
    /// error.
    fn discriminant_value(&mut self, expr: &ConstExprPtr) -> Option<i128> {
        let root = self.files.get(expr.file).tree.syntax().clone();
        let node = expr.value.to_node(&root);
        self.discriminant_expr(expr.file, &node, false)
    }

    fn discriminant_expr(&mut self, file: FileId, node: &ast::Expr, negated: bool) -> Option<i128> {
        let range = node.syntax().text_range();
        match node {
            ast::Expr::ParenExpr(inner) => self.discriminant_expr(file, &inner.expr()?, negated),
            ast::Expr::PrefixExpr(prefix)
                if prefix.op_kind() == Some(ast::UnaryOp::Neg) && !negated =>
            {
                self.discriminant_expr(file, &prefix.expr()?, true)
            }
            ast::Expr::Literal(literal) => match lower_literal(literal) {
                Ok(Literal::Int {
                    value,
                    suffix: None | Some(IntSuffix::Isize),
                }) => {
                    let value = i128::try_from(value)
                        .ok()
                        .map(|v| if negated { -v } else { v });
                    match value.filter(|&v| fits_isize(v)) {
                        Some(value) => Some(value),
                        None => {
                            self.error(
                                file,
                                range,
                                Code::Overflow,
                                "literal out of range for `isize`",
                            );
                            None
                        }
                    }
                }
                Ok(_) => {
                    self.mismatch_isize(file, range);
                    None
                }
                Err(LiteralError::Reported) => None,
                Err(LiteralError::Error(code, message)) => {
                    self.error(file, range, code, message);
                    None
                }
            },
            _ => {
                let message = "discriminants other than integer literals need constant evaluation, which is not supported yet";
                self.error(file, range, Code::NotYetSupported, message);
                None
            }
        }
    }

    fn mismatch_isize(&mut self, file: FileId, range: TextRange) {
        self.error(
            file,
            range,
            Code::TypeMismatch,
            "mismatched types: expected `isize`",
        );
    }
}

/// The discriminant a variant without a written one gets.
enum Next {
    Value(i128),
    /// The previous one is not known (an error was reported).
    Unknown,
    /// The previous one was `isize::MAX`.
    Overflowed,
}

/// `isize` is 32 bits on wasm32.
fn fits_isize(value: i128) -> bool {
    i128::from(i32::MIN) <= value && value <= isize_max()
}

fn isize_max() -> i128 {
    i128::from(i32::MAX)
}
