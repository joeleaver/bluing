//! Region resolution: a walk over a body's HIR in rustc's order, entering
//! a scope for each node.

use bluing_hir::DefId;
use bluing_hir::body::{BinaryOp, Body, BodyOwner, Expr, ExprId, Pat, PatId, Stmt};
use bluing_hir::resolve::{Res, SelfTyOf};

use super::{Scope, ScopeData, ScopeNode, ScopeTree};

/// The scope tree of `body`.
pub fn scope_tree(body: &Body) -> ScopeTree {
    let mut resolver = Resolver {
        body,
        tree: ScopeTree::default(),
        cx: Cx::default(),
        candidates: Vec::new(),
    };
    resolver.resolve_body();
    for (expr, lifetime) in std::mem::take(&mut resolver.candidates) {
        resolver.record_rvalue_scope(expr, lifetime);
    }
    resolver.tree
}

/// Where the walk is: the scope new scopes go in, and the scope new local
/// variables live in.
#[derive(Clone, Copy, Default)]
struct Cx {
    parent: Option<Scope>,
    var_parent: Option<Scope>,
}

struct Resolver<'a> {
    body: &'a Body,
    tree: ScopeTree,
    cx: Cx,
    /// Expressions whose temporaries are extended, and to where.
    candidates: Vec<(ExprId, Option<Scope>)>,
}

impl Resolver<'_> {
    fn record_child_scope(&mut self, child: Scope) {
        self.tree.parents.insert(child, self.cx.parent);
    }

    fn enter_scope(&mut self, child: Scope) {
        self.record_child_scope(child);
        self.cx.parent = Some(child);
    }

    /// Enters `node`'s scope, inside a destruction scope if `terminating`.
    fn enter_node_scope_with_dtor(&mut self, node: ScopeNode, terminating: bool) {
        if terminating {
            self.enter_scope(Scope {
                node,
                data: ScopeData::Destruction,
            });
        }
        self.enter_scope(Scope::node(node));
    }

    fn resolve_body(&mut self) {
        let body = self.body;
        self.enter_scope(Scope {
            node: ScopeNode::Body,
            data: ScopeData::CallSite,
        });
        self.enter_scope(Scope {
            node: ScopeNode::Body,
            data: ScopeData::Arguments,
        });
        // The parameters (and `self`) live in the arguments scope.
        self.cx.var_parent = self.cx.parent;
        if let Some(local) = body.self_local
            && let Some(scope) = self.cx.var_parent
        {
            self.tree.vars.insert(local, scope);
        }
        for &param in &body.params {
            self.resolve_pat(param);
        }
        match body.owner {
            BodyOwner::Fn(_) => self.resolve_expr(body.root, true),
            // A constant's temporaries are dropped at its end too, but
            // those the rules that extend a `let` initializer's extend,
            // which live to the end of the program.
            BodyOwner::Const(_) | BodyOwner::Static(_) | BodyOwner::AnonConst(_) => {
                self.cx.var_parent = None;
                self.enter_scope(Scope {
                    node: ScopeNode::Expr(body.root),
                    data: ScopeData::Destruction,
                });
                self.resolve_local(None, Some(body.root));
            }
        }
    }

    fn resolve_pat(&mut self, pat: PatId) {
        self.record_child_scope(Scope::node(ScopeNode::Pat(pat)));
        if let Pat::Bind { local, .. } = self.body.pats[pat]
            && let Some(scope) = self.cx.var_parent
        {
            // The alternatives of an or-pattern bind the same locals.
            self.tree.vars.entry(local).or_insert(scope);
        }
        let mut children = Vec::new();
        self.body.walk_child_pats(pat, |child| children.push(child));
        for child in children {
            self.resolve_pat(child);
        }
    }

    fn resolve_block(&mut self, block_expr: ExprId, terminating: bool) {
        let body = self.body;
        let Expr::Block(block) = &body.exprs[block_expr] else {
            // Lowering made every block position a block expression.
            return self.resolve_expr(block_expr, terminating);
        };
        let outer = self.cx;
        self.enter_node_scope_with_dtor(ScopeNode::Block(block_expr), terminating);
        self.cx.var_parent = self.cx.parent;
        for (index, stmt) in block.stmts.iter().enumerate() {
            let index = index as u32;
            match stmt {
                Stmt::Let {
                    pat,
                    init,
                    else_branch,
                    ..
                } => {
                    // A `let` starts a scope for the rest of the block, in
                    // which its bindings live.
                    let before = self.cx;
                    self.enter_scope(Scope {
                        node: ScopeNode::Block(block_expr),
                        data: ScopeData::Remainder(index),
                    });
                    self.cx.var_parent = self.cx.parent;
                    let after = self.cx;
                    self.resolve_stmt(block_expr, index, |this| {
                        this.resolve_local(Some(*pat), *init);
                    });
                    if let Some(else_branch) = else_branch {
                        // The `else` block drops even extended temporaries,
                        // so it is outside the `let`'s scope.
                        self.cx = before;
                        self.resolve_block(*else_branch, true);
                        self.cx = after;
                    }
                }
                Stmt::Expr { expr, .. } => {
                    let expr = *expr;
                    self.resolve_stmt(block_expr, index, |this| this.resolve_expr(expr, false));
                }
            }
        }
        if let Some(tail) = block.tail {
            // Edition 2024 drops the tail's temporaries before the block's
            // locals.
            self.resolve_expr(tail, true);
        }
        self.cx = outer;
    }

    /// Every statement drops the temporaries it creates.
    fn resolve_stmt(&mut self, block: ExprId, index: u32, walk: impl FnOnce(&mut Self)) {
        let parent = self.cx.parent;
        self.enter_node_scope_with_dtor(ScopeNode::Stmt { block, index }, true);
        walk(self);
        self.cx.parent = parent;
    }

    fn resolve_expr(&mut self, expr: ExprId, terminating: bool) {
        let body = self.body;
        let outer = self.cx;
        self.enter_node_scope_with_dtor(ScopeNode::Expr(expr), terminating);
        match &body.exprs[expr] {
            Expr::Binary {
                op: BinaryOp::Logic(_),
                lhs,
                rhs,
            } => {
                // `&&` and `||` drop each operand's temporaries, but those
                // of a `let` (in a let chain), which live on, and the
                // operands' own `&&` and `||`, which drop theirs already.
                let terminate_lhs = !matches!(
                    body.exprs[*lhs],
                    Expr::Let { .. }
                        | Expr::Binary {
                            op: BinaryOp::Logic(_),
                            ..
                        }
                );
                let terminate_rhs = !matches!(body.exprs[*rhs], Expr::Let { .. });
                self.resolve_expr(*lhs, terminate_lhs);
                self.resolve_expr(*rhs, terminate_rhs);
            }
            Expr::If {
                condition,
                then_branch,
                else_branch,
            } => {
                let expr_cx = self.cx;
                self.enter_scope(Scope {
                    node: ScopeNode::Expr(*then_branch),
                    data: ScopeData::IfThenRescope,
                });
                self.cx.var_parent = self.cx.parent;
                self.resolve_cond(*condition);
                self.resolve_expr(*then_branch, true);
                self.cx = expr_cx;
                if let Some(else_branch) = else_branch {
                    self.resolve_expr(*else_branch, true);
                }
            }
            Expr::Loop {
                body: loop_body, ..
            } => self.resolve_block(*loop_body, true),
            Expr::Match { scrutinee, arms } => {
                self.resolve_expr(*scrutinee, false);
                for (index, arm) in arms.iter().enumerate() {
                    let arm_cx = self.cx;
                    let node = ScopeNode::Arm {
                        match_expr: expr,
                        index: index as u32,
                    };
                    self.enter_node_scope_with_dtor(node, true);
                    self.cx.var_parent = self.cx.parent;
                    self.resolve_pat(arm.pat);
                    if let Some(guard) = arm.guard {
                        // The guard's bindings and temporaries live in a
                        // scope of their own, through the arm's body, so
                        // they are dropped before the pattern's bindings.
                        self.enter_scope(Scope {
                            node,
                            data: ScopeData::MatchGuard,
                        });
                        self.cx.var_parent = self.cx.parent;
                        self.resolve_cond(guard);
                    }
                    // The arm's scope drops the body's temporaries.
                    self.resolve_expr(arm.body, false);
                    self.cx = arm_cx;
                }
            }
            Expr::Let { pat, scrutinee } => {
                self.resolve_expr(*scrutinee, false);
                self.resolve_pat(*pat);
            }
            Expr::Block(_) => self.resolve_block(expr, false),
            // The count is a constant of its own.
            Expr::Repeat { value, .. } => self.resolve_expr(*value, false),
            _ => {
                let mut children = Vec::new();
                body.walk_child_exprs(expr, |child| children.push(child));
                for child in children {
                    self.resolve_expr(child, false);
                }
            }
        }
        self.cx = outer;
    }

    /// The condition of an `if` (or a `while`'s) or a match guard drops
    /// its temporaries before the branch runs, but those of a `let`, which
    /// live into the success branch, and those of `&&` and `||`, whose
    /// operands drop their own.
    fn resolve_cond(&mut self, condition: ExprId) {
        let terminate = !matches!(
            self.body.exprs[condition],
            Expr::Let { .. }
                | Expr::Binary {
                    op: BinaryOp::Logic(_),
                    ..
                }
        );
        self.resolve_expr(condition, terminate);
    }

    /// A `let` (or anything with its temporary rules): temporaries the
    /// initializer borrows or binds by reference live as long as the
    /// bindings.
    fn resolve_local(&mut self, pat: Option<PatId>, init: Option<ExprId>) {
        let lifetime = self.cx.var_parent;
        if let Some(init) = init {
            self.record_rvalue_scope_if_borrow_expr(init, lifetime);
            if pat.is_some_and(|pat| self.is_binding_pat(pat)) {
                self.candidates.push((init, lifetime));
            }
            self.resolve_expr(init, false);
        }
        if let Some(pat) = pat {
            self.resolve_pat(pat);
        }
    }

    /// Whether `pat` binds by reference into the value (`ref x`, also
    /// inside structs, tuples, slices and or-patterns), as written.
    fn is_binding_pat(&self, pat: PatId) -> bool {
        match &self.body.pats[pat] {
            Pat::Bind { annotation, .. } if annotation.by_ref => true,
            Pat::Struct { .. }
            | Pat::TupleStruct { .. }
            | Pat::Tuple { .. }
            | Pat::Slice { .. }
            | Pat::Or(_) => {
                let mut any = false;
                self.body
                    .walk_child_pats(pat, |child| any |= self.is_binding_pat(child));
                any
            }
            Pat::Bind { .. }
            | Pat::Ref { .. }
            | Pat::Missing
            | Pat::Wild
            | Pat::Path(_)
            | Pat::Lit(_)
            | Pat::Range { .. } => false,
        }
    }

    /// Extends the temporaries `expr` borrows into its value: `&temp`, and
    /// through struct, tuple, array and tuple constructor fields, casts,
    /// and the values of blocks, `if` and `match`.
    fn record_rvalue_scope_if_borrow_expr(&mut self, expr: ExprId, lifetime: Option<Scope>) {
        let body = self.body;
        match &body.exprs[expr] {
            Expr::Ref { expr: inner, .. } => {
                self.record_rvalue_scope_if_borrow_expr(*inner, lifetime);
                self.candidates.push((*inner, lifetime));
            }
            Expr::Struct { fields, .. } => {
                for field in fields {
                    self.record_rvalue_scope_if_borrow_expr(field.value, lifetime);
                }
            }
            Expr::Array(elements) | Expr::Tuple(elements) => {
                for &element in elements {
                    self.record_rvalue_scope_if_borrow_expr(element, lifetime);
                }
            }
            Expr::Cast { expr: inner, .. } => {
                self.record_rvalue_scope_if_borrow_expr(*inner, lifetime);
            }
            Expr::Block(block) => {
                if let Some(tail) = block.tail {
                    self.record_rvalue_scope_if_borrow_expr(tail, lifetime);
                }
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.record_rvalue_scope_if_borrow_expr(*then_branch, lifetime);
                if let Some(else_branch) = else_branch {
                    self.record_rvalue_scope_if_borrow_expr(*else_branch, lifetime);
                }
            }
            Expr::Match { arms, .. } => {
                for arm in arms {
                    self.record_rvalue_scope_if_borrow_expr(arm.body, lifetime);
                }
            }
            Expr::Call { callee, args } if self.is_tuple_ctor(*callee) => {
                for &arg in args {
                    self.record_rvalue_scope_if_borrow_expr(arg, lifetime);
                }
            }
            _ => {}
        }
    }

    /// Whether `callee` is a path (not type-relative) to a tuple struct,
    /// tuple variant or `Self` constructor.
    fn is_tuple_ctor(&self, callee: ExprId) -> bool {
        let Expr::Path(bluing_hir::body::PathExpr::Item(path)) = &self.body.exprs[callee] else {
            return false;
        };
        let Some(res) = self.body.path_res(path) else {
            return false;
        };
        res.unresolved_segments == 0
            && matches!(
                res.base,
                Res::Def(DefId::Struct(_) | DefId::Variant(_)) | Res::SelfTy(SelfTyOf::Impl(_))
            )
    }

    /// Gives `expr`, and the places it is a projection of, the extended
    /// temporary scope.
    fn record_rvalue_scope(&mut self, expr: ExprId, lifetime: Option<Scope>) {
        let mut expr = expr;
        loop {
            self.tree.extended.insert(expr, lifetime);
            expr = match &self.body.exprs[expr] {
                Expr::Ref { expr: inner, .. }
                | Expr::Field { base: inner, .. }
                | Expr::Index { base: inner, .. }
                | Expr::Unary {
                    op: bluing_hir::body::UnaryOp::Deref,
                    expr: inner,
                } => *inner,
                _ => return,
            };
        }
    }
}
