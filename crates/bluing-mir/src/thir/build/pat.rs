//! Patterns, with the references default binding modes dereference made
//! explicit, and constants as values.

use std::collections::HashSet;

use bluing_base::{Code, Diagnostic, TextRange};
use bluing_hir::DefId;
use bluing_hir::body::{
    BodyOwner, Expr as HirExpr, ExprId as HirExprId, Literal, LocalId, Pat as HirPat, PatId,
    PathExpr, UnaryOp,
};
use bluing_hir::hir::Container;
use bluing_hir::resolve::{FieldOwner, Res};
use bluing_ty::layout;
use bluing_ty::ty::{Mutability, Ty, TyKind, UintTy};
use bluing_typeck::AssocValue;

use super::Builder;
use crate::thir::{ConstValue, FieldPat, Pat, PatKind};

impl Builder<'_, '_> {
    /// A whole pattern (of a `let`, parameter, arm or condition).
    pub(super) fn pat_top(&mut self, pat: PatId) -> Pat {
        let mut seen = HashSet::new();
        self.pat(pat, &mut seen)
    }

    fn pat(&mut self, pat: PatId, seen: &mut HashSet<LocalId>) -> Pat {
        let ty = self.results.pat_tys[pat];
        let range = self.body.pat_ranges.get(pat).copied().unwrap_or_default();
        let kind = self.pat_kind(pat, ty, seen);
        let mut lowered = Pat { ty, range, kind };
        // Each reference a default binding mode dereferenced, innermost
        // last.
        if let Some(outer) = self.results.pat_adjustments.get(pat) {
            for &ref_ty in outer.iter().rev() {
                lowered = Pat {
                    ty: ref_ty,
                    range,
                    kind: PatKind::Deref {
                        subpattern: Box::new(lowered),
                    },
                };
            }
        }
        lowered
    }

    fn pat_kind(&mut self, pat: PatId, ty: Ty, seen: &mut HashSet<LocalId>) -> PatKind {
        let body = self.body;
        let range = body.pat_ranges.get(pat).copied().unwrap_or_default();
        match &body.pats[pat] {
            HirPat::Missing => unreachable!("THIR is only built for bodies without errors"),
            HirPat::Wild => PatKind::Wild,
            HirPat::Bind { local, subpat, .. } => PatKind::Binding {
                local: *local,
                var_ty: self.results.local_tys[*local],
                mode: self.results.binding_modes[pat],
                mutable: body.locals[*local].mutable,
                subpattern: subpat.map(|sub| Box::new(self.pat(sub, seen))),
                is_primary: seen.insert(*local),
                lint_root: self.lint_root(range),
            },
            HirPat::Tuple { elements, rest } => {
                let TyKind::Tuple(list) = self.cx.interner.kind(ty) else {
                    unreachable!("a tuple pattern has a tuple type")
                };
                let arity = self.cx.interner.tys(*list).len();
                PatKind::Leaf {
                    subpatterns: self.spread(elements, *rest, arity, seen),
                }
            }
            HirPat::TupleStruct { elements, rest, .. } => {
                let owner = self.results.pat_owners[pat];
                let arity = self.field_count(owner);
                let subpatterns = self.spread(elements, *rest, arity, seen);
                self.owner_pat(owner, ty, subpatterns)
            }
            HirPat::Struct { fields, .. } => {
                let owner = self.results.pat_owners[pat];
                let subpatterns = fields
                    .iter()
                    .map(|field| FieldPat {
                        field: self.field_index(owner, &field.name),
                        pattern: self.pat(field.pat, seen),
                    })
                    .collect();
                self.owner_pat(owner, ty, subpatterns)
            }
            HirPat::Path(expr) => match self.results.pat_owners.get(pat) {
                Some(&owner) => self.owner_pat(owner, ty, Vec::new()),
                None => match self.const_value(*expr, ty) {
                    Some(value) => self.const_pat(value, ty, range),
                    None => PatKind::Error,
                },
            },
            HirPat::Lit(expr) => {
                let value = literal_value(body, *expr, ty, &self.cx.interner);
                self.const_pat(value, ty, range)
            }
            HirPat::Range {
                start,
                end,
                inclusive,
            } => self.range_pat(range, ty, *start, *end, *inclusive),
            HirPat::Ref { pat: inner, .. } => PatKind::Deref {
                subpattern: Box::new(self.pat(*inner, seen)),
            },
            HirPat::Slice {
                prefix,
                rest,
                suffix,
            } => {
                let prefix = prefix.iter().map(|&p| self.pat(p, seen)).collect();
                let slice = rest.map(|p| Box::new(self.pat(p, seen)));
                let suffix = suffix.iter().map(|&p| self.pat(p, seen)).collect();
                match self.cx.interner.kind(ty) {
                    TyKind::Array(..) => PatKind::Array {
                        prefix,
                        slice,
                        suffix,
                    },
                    _ => PatKind::Slice {
                        prefix,
                        slice,
                        suffix,
                    },
                }
            }
            HirPat::Or(alternatives) => PatKind::Or {
                pats: alternatives.iter().map(|&p| self.pat(p, seen)).collect(),
            },
        }
    }

    /// The fields of a tuple pattern with `..` at `rest`, numbered by the
    /// field each matches.
    fn spread(
        &mut self,
        elements: &[PatId],
        rest: Option<usize>,
        arity: usize,
        seen: &mut HashSet<LocalId>,
    ) -> Vec<FieldPat> {
        let split = rest.unwrap_or(elements.len());
        let skipped = arity - elements.len();
        elements
            .iter()
            .enumerate()
            .map(|(position, &element)| FieldPat {
                field: if position < split {
                    position
                } else {
                    position + skipped
                },
                pattern: self.pat(element, seen),
            })
            .collect()
    }

    fn owner_pat(&mut self, owner: FieldOwner, ty: Ty, subpatterns: Vec<FieldPat>) -> PatKind {
        match owner {
            FieldOwner::Struct(_) => PatKind::Leaf { subpatterns },
            FieldOwner::Variant(variant) => {
                let TyKind::Adt(_, substs) = self.cx.interner.kind(ty) else {
                    unreachable!("a variant pattern has an enum type")
                };
                PatKind::Variant {
                    variant,
                    substs: *substs,
                    subpatterns,
                }
            }
        }
    }

    /// The pattern a constant of type `ty` is, as rustc makes it: a string
    /// matches the `str` its reference points to, and a byte string the
    /// array or slice of its bytes.
    fn const_pat(&mut self, value: ConstValue, ty: Ty, range: TextRange) -> PatKind {
        let pointee = match self.cx.interner.kind(ty) {
            TyKind::Ref(_, pointee, _) => *pointee,
            _ => return PatKind::Constant { value },
        };
        let kind = match value {
            ConstValue::Str(_) => PatKind::Constant { value },
            ConstValue::ByteStr(bytes) => {
                let u8_ty = self.cx.interner.intern(TyKind::Uint(UintTy::U8));
                let prefix = bytes
                    .into_iter()
                    .map(|byte| Pat {
                        ty: u8_ty,
                        range,
                        kind: PatKind::Constant {
                            value: ConstValue::Int(u128::from(byte)),
                        },
                    })
                    .collect();
                match self.cx.interner.kind(pointee) {
                    TyKind::Array(..) => PatKind::Array {
                        prefix,
                        slice: None,
                        suffix: Vec::new(),
                    },
                    _ => PatKind::Slice {
                        prefix,
                        slice: None,
                        suffix: Vec::new(),
                    },
                }
            }
            other => unreachable!("a constant {other:?} of reference type"),
        };
        PatKind::Deref {
            subpattern: Box::new(Pat {
                ty: pointee,
                range,
                kind,
            }),
        }
    }

    /// The value of a literal, negated literal or constant in a pattern, of
    /// type `ty`; `None` after reporting a constant whose value is not
    /// supported yet.
    pub(super) fn const_value(&mut self, expr: HirExprId, ty: Ty) -> Option<ConstValue> {
        let body = self.body;
        let HirExpr::Path(PathExpr::Item(path)) = &body.exprs[expr] else {
            return Some(literal_value(body, expr, ty, &self.cx.interner));
        };
        let id = match self.results.assoc_values.get(expr) {
            Some(AssocValue::Const(id)) => *id,
            _ => match body.path_res(path).map(|res| res.base) {
                Some(Res::Def(DefId::Const(id))) => id,
                other => unreachable!("a constant pattern resolved to {other:?}"),
            },
        };
        let range = body.expr_ranges[expr];
        if let Container::Trait(_) = self.cx.hir.consts[id].container {
            let message = "constants of traits in patterns are not supported yet";
            self.error(range, Code::NotYetSupported, message);
            return None;
        }
        let supported = match self.cx.interner.kind(ty) {
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) => {
                true
            }
            &TyKind::Ref(_, pointee, Mutability::Not) => {
                matches!(self.cx.interner.kind(pointee), TyKind::Str)
            }
            _ => false,
        };
        if !supported {
            let message = format!(
                "constants of type `{}` in patterns are not supported yet",
                self.cx.display(ty, Some(self.generics))
            );
            self.error(range, Code::NotYetSupported, message);
            return None;
        }
        let const_body = &self.bodies[&BodyOwner::Const(id)];
        if !is_literal(const_body, const_body.root) {
            let message = "constants in patterns whose value is not a literal need constant evaluation, which is not supported yet";
            self.error(range, Code::NotYetSupported, message);
            return None;
        }
        Some(literal_value(
            const_body,
            const_body.root,
            ty,
            &self.cx.interner,
        ))
    }

    pub(super) fn error(&mut self, range: TextRange, code: Code, message: impl Into<String>) {
        let diagnostic = Diagnostic::new(self.body.file, range, code, message);
        self.diagnostics.push(diagnostic);
    }
}

/// Whether `expr` is a literal or negated literal, in blocks or
/// parentheses without statements.
fn is_literal(body: &bluing_hir::body::Body, expr: HirExprId) -> bool {
    match &body.exprs[expr] {
        HirExpr::Literal(_) => true,
        HirExpr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => matches!(body.exprs[*inner], HirExpr::Literal(_)),
        HirExpr::Block(block) if block.stmts.is_empty() => {
            block.tail.is_some_and(|tail| is_literal(body, tail))
        }
        _ => false,
    }
}

/// The value of literal `expr` (or a negated one) of type `ty`.
fn literal_value(
    body: &bluing_hir::body::Body,
    expr: HirExprId,
    ty: Ty,
    interner: &bluing_ty::ty::Interner,
) -> ConstValue {
    let (lit, neg) = match &body.exprs[expr] {
        HirExpr::Literal(lit) => (lit, false),
        HirExpr::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => match &body.exprs[*inner] {
            HirExpr::Literal(lit) => (lit, true),
            other => unreachable!("a negated pattern constant {other:?}"),
        },
        // A block or parentheses around the literal of a constant.
        HirExpr::Block(block) if block.stmts.is_empty() && block.tail.is_some() => {
            return literal_value(body, block.tail.expect("checked above"), ty, interner);
        }
        other => unreachable!("a pattern constant {other:?}"),
    };
    match lit {
        Literal::Bool(value) => ConstValue::Bool(*value),
        Literal::Char(c) => ConstValue::Char(*c),
        Literal::Byte(b) => ConstValue::Int(u128::from(*b)),
        Literal::Int { value, .. } => {
            let bits = match interner.kind(ty) {
                TyKind::Int(int) => layout::int_bits(*int),
                TyKind::Uint(uint) => layout::uint_bits(*uint),
                other => unreachable!("an integer pattern of type {other:?}"),
            };
            let value = if neg { value.wrapping_neg() } else { *value };
            let mask = if bits == 128 {
                u128::MAX
            } else {
                (1 << bits) - 1
            };
            ConstValue::Int(value & mask)
        }
        Literal::Float { text, .. } => ConstValue::Float(if neg {
            format!("-{text}")
        } else {
            text.clone()
        }),
        Literal::Str(s) => ConstValue::Str(s.clone()),
        Literal::ByteStr(bytes) => ConstValue::ByteStr(bytes.clone()),
    }
}
