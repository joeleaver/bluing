//! A readable form of THIR, for tests: one node per line, indented by
//! depth, with each expression's type.

use std::fmt::Write;

use bluing_ty::TyCx;

use super::{ExprId, ExprKind, Pat, PatKind, Stmt, Thir};

/// Prints the expression `root` of `thir`. With `scopes`, the scope
/// wrappers around expressions are shown too.
pub fn print(thir: &Thir, root: ExprId, cx: &TyCx<'_>, scopes: bool) -> String {
    let mut printer = Printer {
        thir,
        cx,
        scopes,
        out: String::new(),
    };
    printer.expr(root, 0);
    printer.out
}

struct Printer<'a> {
    thir: &'a Thir,
    cx: &'a TyCx<'a>,
    scopes: bool,
    out: String,
}

impl Printer<'_> {
    fn line(&mut self, depth: usize, text: &str) {
        let _ = writeln!(self.out, "{}{text}", "  ".repeat(depth));
    }

    fn expr(&mut self, id: ExprId, depth: usize) {
        let expr = &self.thir.exprs[id];
        if let ExprKind::Scope { scope, value, .. } = &expr.kind {
            if !self.scopes {
                return self.expr(*value, depth);
            }
            self.line(depth, &format!("Scope {:?}", scope.data));
            return self.expr(*value, depth + 1);
        }
        let ty = self.cx.display(expr.ty, None);
        let (head, children): (String, Vec<ExprId>) = match &expr.kind {
            ExprKind::Scope { .. } => unreachable!("handled above"),
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
                ..
            } => {
                let mut children = vec![*condition, *then_branch];
                children.extend(else_branch);
                ("If".into(), children)
            }
            ExprKind::Call { fun, args, .. } => {
                let mut children = vec![*fun];
                children.extend(args);
                ("Call".into(), children)
            }
            ExprKind::Deref { arg } => ("Deref".into(), vec![*arg]),
            ExprKind::Binary { op, lhs, rhs } => (format!("Binary {op:?}"), vec![*lhs, *rhs]),
            ExprKind::Compare { op, lhs, rhs } => (format!("Compare {op:?}"), vec![*lhs, *rhs]),
            ExprKind::LogicalOp { op, lhs, rhs } => (format!("LogicalOp {op:?}"), vec![*lhs, *rhs]),
            ExprKind::Unary { op, arg } => (format!("Unary {op:?}"), vec![*arg]),
            ExprKind::Cast { source } => ("Cast".into(), vec![*source]),
            ExprKind::Use { source } => ("Use".into(), vec![*source]),
            ExprKind::NeverToAny { source } => ("NeverToAny".into(), vec![*source]),
            ExprKind::PointerCoercion {
                cast,
                source,
                is_from_as_cast,
            } => {
                let as_cast = if *is_from_as_cast { " (as cast)" } else { "" };
                (format!("PointerCoercion {cast:?}{as_cast}"), vec![*source])
            }
            ExprKind::Loop { body } => ("Loop".into(), vec![*body]),
            ExprKind::Let { expr, pat } => {
                self.line(depth, &format!("Let: {ty}"));
                self.pat(pat, depth + 1);
                return self.expr(*expr, depth + 1);
            }
            ExprKind::Match { scrutinee, arms } => {
                self.line(depth, &format!("Match: {ty}"));
                self.expr(*scrutinee, depth + 1);
                for &arm in arms {
                    let arm = &self.thir.arms[arm];
                    self.line(depth + 1, "Arm");
                    self.pat(&arm.pattern, depth + 2);
                    if let Some(guard) = arm.guard {
                        self.line(depth + 2, "Guard");
                        self.expr(guard, depth + 3);
                    }
                    self.expr(arm.body, depth + 2);
                }
                return;
            }
            ExprKind::Block { block } => {
                let block = &self.thir.blocks[*block];
                self.line(depth, &format!("Block: {ty}"));
                for &stmt in &block.stmts {
                    match &self.thir.stmts[stmt] {
                        Stmt::Expr { expr, .. } => {
                            self.line(depth + 1, "Stmt");
                            self.expr(*expr, depth + 2);
                        }
                        Stmt::Let {
                            pattern,
                            initializer,
                            else_block,
                            ..
                        } => {
                            self.line(depth + 1, "Let");
                            self.pat(pattern, depth + 2);
                            if let Some(init) = initializer {
                                self.expr(*init, depth + 2);
                            }
                            if else_block.is_some() {
                                self.line(depth + 2, "Else");
                            }
                        }
                    }
                }
                if let Some(tail) = block.expr {
                    self.expr(tail, depth + 1);
                }
                return;
            }
            ExprKind::Assign { lhs, rhs } => ("Assign".into(), vec![*lhs, *rhs]),
            ExprKind::AssignOp { op, lhs, rhs } => (format!("AssignOp {op:?}"), vec![*lhs, *rhs]),
            ExprKind::Field { lhs, index } => (format!("Field {index}"), vec![*lhs]),
            ExprKind::Index { lhs, index } => ("Index".into(), vec![*lhs, *index]),
            ExprKind::VarRef { local } => (format!("VarRef {}", local.into_raw()), Vec::new()),
            ExprKind::Borrow { kind, arg } => (format!("Borrow {kind:?}"), vec![*arg]),
            ExprKind::RawBorrow { mutability, arg } => {
                (format!("RawBorrow {mutability:?}"), vec![*arg])
            }
            ExprKind::Break { value, .. } => ("Break".into(), value.iter().copied().collect()),
            ExprKind::Continue { .. } => ("Continue".into(), Vec::new()),
            ExprKind::Return { value } => ("Return".into(), value.iter().copied().collect()),
            ExprKind::Repeat { value, count } => (format!("Repeat {count:?}"), vec![*value]),
            ExprKind::Array { fields } => ("Array".into(), fields.clone()),
            ExprKind::Tuple { fields } => ("Tuple".into(), fields.clone()),
            ExprKind::Adt(adt) => {
                let mut children: Vec<ExprId> = adt.fields.iter().map(|f| f.expr).collect();
                let indices: Vec<usize> = adt.fields.iter().map(|f| f.index).collect();
                children.extend(adt.base.as_ref().map(|base| base.base));
                (format!("Adt fields {indices:?}"), children)
            }
            ExprKind::Literal { lit, neg } => {
                let sign = if *neg { "-" } else { "" };
                (format!("Literal {sign}{lit:?}"), Vec::new())
            }
            ExprKind::NonHirLiteral { bits } => (format!("NonHirLiteral {bits}"), Vec::new()),
            ExprKind::ZstLiteral => ("ZstLiteral".into(), Vec::new()),
            ExprKind::NamedConst { .. } => ("NamedConst".into(), Vec::new()),
            ExprKind::ConstParam { .. } => ("ConstParam".into(), Vec::new()),
            ExprKind::StaticRef { .. } => ("StaticRef".into(), Vec::new()),
        };
        self.line(depth, &format!("{head}: {ty}"));
        for child in children {
            self.expr(child, depth + 1);
        }
    }

    fn pat(&mut self, pat: &Pat, depth: usize) {
        let ty = self.cx.display(pat.ty, None);
        match &pat.kind {
            PatKind::Wild => self.line(depth, &format!("PatWild: {ty}")),
            PatKind::Binding {
                local,
                mode,
                subpattern,
                ..
            } => {
                self.line(
                    depth,
                    &format!("PatBinding {} {mode:?}: {ty}", local.into_raw()),
                );
                if let Some(sub) = subpattern {
                    self.pat(sub, depth + 1);
                }
            }
            PatKind::Variant { subpatterns, .. } | PatKind::Leaf { subpatterns } => {
                let name = match pat.kind {
                    PatKind::Variant { .. } => "PatVariant",
                    _ => "PatLeaf",
                };
                self.line(depth, &format!("{name}: {ty}"));
                for field in subpatterns {
                    self.line(depth + 1, &format!("field {}", field.field));
                    self.pat(&field.pattern, depth + 2);
                }
            }
            PatKind::Deref { subpattern } => {
                self.line(depth, &format!("PatDeref: {ty}"));
                self.pat(subpattern, depth + 1);
            }
            PatKind::Constant { value } => self.line(depth, &format!("PatConst {value:?}: {ty}")),
            PatKind::Range { lo, hi, inclusive } => {
                self.line(depth, &format!("PatRange {lo:?} {hi:?} {inclusive}: {ty}"))
            }
            PatKind::Slice {
                prefix,
                slice,
                suffix,
            }
            | PatKind::Array {
                prefix,
                slice,
                suffix,
            } => {
                self.line(depth, &format!("PatSlice: {ty}"));
                for p in prefix.iter().chain(slice.as_deref()).chain(suffix) {
                    self.pat(p, depth + 1);
                }
            }
            PatKind::Or { pats } => {
                self.line(depth, &format!("PatOr: {ty}"));
                for p in pats {
                    self.pat(p, depth + 1);
                }
            }
            PatKind::Error => self.line(depth, &format!("PatError: {ty}")),
        }
    }
}
