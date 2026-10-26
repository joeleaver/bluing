//! Region scopes: where each value of a body lives and when its
//! temporaries are dropped, computed from the body's HIR as rustc's region
//! resolution computes them (`rustc_hir_analysis::check::region`, edition
//! 2024). Borrow checking compares these with how long borrows last, and
//! MIR building places storage and drops by them.
//!
//! Every expression, block, statement, pattern and match arm is a scope;
//! some also have a destruction scope around them (they are "terminating":
//! the temporaries created in them are dropped when they end). A
//! temporary's scope is its innermost destruction scope, unless the
//! temporary is extended: `let x = &temp();` keeps `temp()` alive for the
//! rest of the block.

mod resolve;

use std::collections::HashMap;

use bluing_hir::body::{ExprId, LocalId, PatId};

pub use resolve::scope_tree;

/// A syntactic node that is a scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScopeNode {
    Expr(ExprId),
    /// The block of a block expression (rustc has a node for both).
    Block(ExprId),
    /// A statement of a block.
    Stmt {
        block: ExprId,
        index: u32,
    },
    Pat(PatId),
    /// An arm of a `match`.
    Arm {
        match_expr: ExprId,
        index: u32,
    },
    /// The temporaries of a condition that is not a let chain, which
    /// rustc's lowering wraps in `DropTemps` (so they are dropped before
    /// the branches run).
    DropTemps(ExprId),
    /// The whole body (for its call site and arguments scopes).
    Body,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ScopeData {
    Node,
    /// The whole call, including the arguments.
    CallSite,
    /// The arguments, from the start of the call.
    Arguments,
    /// The node and the destructors of its temporaries.
    Destruction,
    /// The `then` branch of an `if`, and its condition: in edition 2024
    /// the condition's temporaries are dropped before the `else` branch.
    IfThenRescope,
    /// The rest of a block from the `let` statement at this index.
    Remainder(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Scope {
    pub node: ScopeNode,
    pub data: ScopeData,
}

impl Scope {
    pub fn node(node: ScopeNode) -> Scope {
        Scope {
            node,
            data: ScopeData::Node,
        }
    }
}

/// The scopes of one body.
#[derive(Debug, Default)]
pub struct ScopeTree {
    /// Each scope's enclosing scope (none for the outermost).
    parents: HashMap<Scope, Option<Scope>>,
    /// The scope each local variable lives in.
    vars: HashMap<LocalId, Scope>,
    /// Where extended temporaries live: in a scope, or (`None`) to the end
    /// of the program, in constants.
    extended: HashMap<ExprId, Option<Scope>>,
}

impl ScopeTree {
    pub fn parent(&self, scope: Scope) -> Option<Scope> {
        self.parents.get(&scope).copied().flatten()
    }

    /// Whether `scope` was recorded.
    pub fn contains(&self, scope: Scope) -> bool {
        self.parents.contains_key(&scope)
    }

    /// The scope local `local` lives in.
    pub fn var_scope(&self, local: LocalId) -> Option<Scope> {
        self.vars.get(&local).copied()
    }

    /// The destruction scope around `node`, if it is terminating.
    pub fn destruction_scope(&self, node: ScopeNode) -> Option<Scope> {
        let scope = Scope {
            node,
            data: ScopeData::Destruction,
        };
        self.contains(scope).then_some(scope)
    }

    /// Where the temporary holding `expr`'s value lives: its extended scope,
    /// or else the node inside its innermost destruction scope. `None`
    /// means to the end of the program (a constant's temporaries).
    pub fn temporary_scope(&self, expr: ExprId) -> Option<Scope> {
        if let Some(&extended) = self.extended.get(&expr) {
            return extended;
        }
        self.node_temporary_scope(ScopeNode::Expr(expr))
    }

    /// Where the temporaries of `node` live, by its innermost destruction
    /// scope alone.
    pub fn node_temporary_scope(&self, node: ScopeNode) -> Option<Scope> {
        let mut scope = Scope::node(node);
        while let Some(parent) = self.parent(scope) {
            match parent.data {
                ScopeData::Destruction => return Some(scope),
                ScopeData::IfThenRescope => return Some(parent),
                _ => scope = parent,
            }
        }
        None
    }

    /// Whether `inner` is `outer` or inside it.
    pub fn is_subscope_of(&self, inner: Scope, outer: Scope) -> bool {
        let mut scope = inner;
        loop {
            if scope == outer {
                return true;
            }
            match self.parent(scope) {
                Some(parent) => scope = parent,
                None => return false,
            }
        }
    }
}
