//! What an attribute is on, and which attributes rustc accepts there.
//!
//! Attributes on expressions are unstable (`stmt_expr_attributes`) except
//! on an expression that is a whole statement, a block's tail, or an
//! element of a call's arguments, a tuple or an array. Elsewhere each
//! attribute has the targets rustc 1.98 accepts; where rustc only warns
//! (`#[inline]` on a struct field), Bluing accepts it silently.

use ra_ap_syntax::{AstNode, SyntaxKind, SyntaxNode, ast};

/// What an attribute applies to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Target {
    Fn(FnKind),
    Struct,
    Enum,
    Union,
    Variant,
    Field,
    Trait,
    Impl {
        of_trait: bool,
    },
    AssocConst,
    AssocType,
    Const,
    Static,
    TypeAlias,
    /// A module or the crate (inner attributes of a file).
    Mod,
    Use,
    Let,
    /// An expression in a position where attributes are stable.
    Expr,
    /// An expression in any other position.
    UnstableExpr,
    Arm,
    Param,
    TypeParam,
    LifetimeParam,
    ConstParam,
    ExprField,
    PatField,
    /// An `extern` block (library mode only).
    ForeignMod,
    /// Anything else, which rustc's parser does not allow attributes on.
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum FnKind {
    /// A function in a module, or an inherent method.
    Plain,
    /// A trait method without a body.
    Required,
    /// A trait method with a body.
    Provided,
    /// A method of a trait impl.
    InTraitImpl,
}

impl Target {
    /// What the attribute (or doc comment) `node` is on.
    pub(super) fn of(node: &SyntaxNode, inner: bool) -> Target {
        let Some(parent) = node.parent() else {
            return Target::Other;
        };
        if inner {
            return match parent.kind() {
                SyntaxKind::SOURCE_FILE => Target::Mod,
                // A module's, an impl's or a trait's item list, or a
                // function's body (other blocks are a syntax error).
                SyntaxKind::ITEM_LIST | SyntaxKind::ASSOC_ITEM_LIST => parent
                    .parent()
                    .map_or(Target::Other, |owner| owner_target(&owner)),
                SyntaxKind::STMT_LIST => parent
                    .parent()
                    .and_then(|block| block.parent())
                    .map_or(Target::Other, |owner| owner_target(&owner)),
                _ => Target::Other,
            };
        }
        if ast::Expr::can_cast(parent.kind()) {
            return if stable_expr_position(&parent) {
                Target::Expr
            } else {
                Target::UnstableExpr
            };
        }
        owner_target(&parent)
    }
}

/// The target of an attribute whose parent node is `owner`.
fn owner_target(owner: &SyntaxNode) -> Target {
    match owner.kind() {
        SyntaxKind::FN => Target::Fn(fn_kind(owner)),
        SyntaxKind::STRUCT => Target::Struct,
        SyntaxKind::ENUM => Target::Enum,
        SyntaxKind::UNION => Target::Union,
        SyntaxKind::VARIANT => Target::Variant,
        SyntaxKind::RECORD_FIELD | SyntaxKind::TUPLE_FIELD => Target::Field,
        SyntaxKind::TRAIT => Target::Trait,
        SyntaxKind::IMPL => Target::Impl {
            of_trait: ast::Impl::cast(owner.clone()).is_some_and(|it| it.trait_().is_some()),
        },
        SyntaxKind::CONST if in_assoc_items(owner) => Target::AssocConst,
        SyntaxKind::CONST => Target::Const,
        SyntaxKind::TYPE_ALIAS if in_assoc_items(owner) => Target::AssocType,
        SyntaxKind::TYPE_ALIAS => Target::TypeAlias,
        SyntaxKind::STATIC => Target::Static,
        SyntaxKind::MODULE | SyntaxKind::SOURCE_FILE => Target::Mod,
        SyntaxKind::USE => Target::Use,
        SyntaxKind::EXTERN_BLOCK => Target::ForeignMod,
        SyntaxKind::LET_STMT => Target::Let,
        SyntaxKind::EXPR_STMT => Target::Expr,
        SyntaxKind::MATCH_ARM => Target::Arm,
        SyntaxKind::PARAM | SyntaxKind::SELF_PARAM => Target::Param,
        SyntaxKind::TYPE_PARAM => Target::TypeParam,
        SyntaxKind::LIFETIME_PARAM => Target::LifetimeParam,
        SyntaxKind::CONST_PARAM => Target::ConstParam,
        SyntaxKind::RECORD_EXPR_FIELD => Target::ExprField,
        SyntaxKind::RECORD_PAT_FIELD => Target::PatField,
        _ => Target::Other,
    }
}

fn in_assoc_items(item: &SyntaxNode) -> bool {
    item.parent()
        .is_some_and(|parent| parent.kind() == SyntaxKind::ASSOC_ITEM_LIST)
}

fn fn_kind(item: &SyntaxNode) -> FnKind {
    let container = item
        .parent()
        .filter(|parent| parent.kind() == SyntaxKind::ASSOC_ITEM_LIST)
        .and_then(|list| list.parent());
    match container.as_ref().map(SyntaxNode::kind) {
        Some(SyntaxKind::TRAIT) => {
            let has_body = ast::Fn::cast(item.clone()).is_some_and(|it| it.body().is_some());
            if has_body {
                FnKind::Provided
            } else {
                FnKind::Required
            }
        }
        Some(SyntaxKind::IMPL) => {
            let of_trait = container
                .and_then(ast::Impl::cast)
                .is_some_and(|it| it.trait_().is_some());
            if of_trait {
                FnKind::InTraitImpl
            } else {
                FnKind::Plain
            }
        }
        _ => FnKind::Plain,
    }
}

/// Whether attributes on `expr` are stable: it is a whole statement, a
/// block's tail, or an argument, tuple element or array element.
fn stable_expr_position(expr: &SyntaxNode) -> bool {
    let Some(parent) = expr.parent() else {
        return false;
    };
    match parent.kind() {
        SyntaxKind::EXPR_STMT | SyntaxKind::STMT_LIST | SyntaxKind::ARG_LIST => true,
        SyntaxKind::TUPLE_EXPR => true,
        // Not the element of a repeat expression `[x; N]`.
        SyntaxKind::ARRAY_EXPR => {
            ast::ArrayExpr::cast(parent).is_some_and(|array| array.semicolon_token().is_none())
        }
        _ => false,
    }
}

/// Whether rustc accepts the built-in attribute `name` on `target`, for
/// the attributes Bluing allows. Lint levels go everywhere.
pub(super) fn accepts(name: &str, target: Target) -> bool {
    use Target::*;
    if bluing_base::lint::Level::from_attr_name(name).is_some() {
        return true;
    }
    if target == Param {
        // Only lint levels (and `cfg`) may be on parameters.
        return false;
    }
    match name {
        "inline" => matches!(target, Fn(_) | Field | AssocConst | Arm),
        "cold" | "must_use" | "doc" => true,
        "deprecated" => !matches!(
            target,
            Impl { of_trait: true }
                | Fn(FnKind::InTraitImpl)
                | TypeParam
                | LifetimeParam
                | ConstParam
                | ExprField
                | PatField
        ),
        "repr" => matches!(target, Struct | Enum | Union),
        "link" => target == ForeignMod,
        _ => true,
    }
}

/// How rustc names a target in "cannot be used on" errors.
pub(super) fn describe(target: Target) -> &'static str {
    use Target::*;
    match target {
        Fn(FnKind::Plain) => "functions",
        Fn(FnKind::Required) => "required trait methods",
        Fn(FnKind::Provided) => "provided trait methods",
        Fn(FnKind::InTraitImpl) => "trait methods in impl blocks",
        Struct => "structs",
        Enum => "enums",
        Union => "unions",
        Variant => "enum variants",
        Field => "struct fields",
        Trait => "traits",
        Impl { of_trait: false } => "inherent impl blocks",
        Impl { of_trait: true } => "trait impl blocks",
        AssocConst => "associated consts",
        AssocType => "associated types",
        Const => "constants",
        Static => "statics",
        TypeAlias => "type aliases",
        Mod => "modules",
        Use => "use statements",
        ForeignMod => "foreign modules",
        Let => "statements",
        Expr | UnstableExpr => "expressions",
        Arm => "match arms",
        Param => "function parameters",
        TypeParam => "type parameters",
        LifetimeParam => "lifetime parameters",
        ConstParam => "const parameters",
        ExprField => "struct fields",
        PatField => "pattern fields",
        Other => "this position",
    }
}
