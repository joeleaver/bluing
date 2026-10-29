//! The attribute allowlist. Every attribute is either known and accepted,
//! explicitly not supported yet, or rejected; none is silently ignored.
//! Accepted attributes must also be where rustc accepts them.

mod input;
mod lint;
mod target;

use bluing_base::Code;
use ra_ap_syntax::{AstNode, NodeOrToken, SyntaxKind, TextRange, ast};

use crate::{Options, Sink};
pub use lint::{LintAttr, LintAttrName, lint_attr};
use target::Target;

/// The derives the compiler implements itself.
pub const BUILTIN_DERIVES: &[&str] = &[
    "Debug",
    "Clone",
    "Copy",
    "PartialEq",
    "Eq",
    "PartialOrd",
    "Ord",
    "Hash",
    "Default",
];

/// Tool namespaces whose attributes are inert (`#[rustfmt::skip]`).
const INERT_TOOLS: &[&str] = &["rustfmt", "clippy"];

/// The forms an attribute can take.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    /// `#[name]`
    Word,
    /// `#[name(...)]`
    List,
    /// `#[name = value]`
    KeyValue,
}

pub(crate) fn check(attr: &ast::Attr, options: &Options, sink: &mut Sink<'_>) {
    let range = attr.syntax().text_range();
    let target = Target::of(attr.syntax(), attr.kind() == ast::AttrKind::Inner);
    if target == Target::UnstableExpr {
        return unstable_expr_attr(range, sink);
    }
    // A missing meta is a syntax error, already reported by the parser.
    if let Some(meta) = attr.meta() {
        if is_lint_level(&meta) {
            lint::check(attr, sink);
        }
        check_meta(&meta, range, target, options, sink);
    }
}

/// Doc comments are `doc` attributes, and go where those go.
pub(crate) fn check_doc_comment(comment: &ast::DocComment, sink: &mut Sink<'_>) {
    let range = comment.syntax().text_range();
    match Target::of(comment.syntax(), comment.kind() == ast::AttrKind::Inner) {
        Target::UnstableExpr => unstable_expr_attr(range, sink),
        Target::Param => {
            let message = "documentation comments cannot be applied to function parameters";
            sink.error(range, Code::Attribute, message);
        }
        _ => {}
    }
}

fn unstable_expr_attr(range: TextRange, sink: &mut Sink<'_>) {
    let message = "attributes on expressions are unstable, except on statements, block tails, \
                   arguments and elements of tuples and arrays";
    sink.error(range, Code::Unsupported, message);
}

fn is_lint_level(meta: &ast::Meta) -> bool {
    meta.path()
        .and_then(|path| path.as_single_name_ref())
        .is_some_and(|name| bluing_base::lint::Level::from_attr_name(name.text()).is_some())
}

fn check_meta(
    meta: &ast::Meta,
    range: TextRange,
    target: Target,
    options: &Options,
    sink: &mut Sink<'_>,
) {
    let (path, shape) = match meta {
        ast::Meta::CfgMeta(_) => {
            return sink.error(
                range,
                Code::NotYetSupported,
                "`#[cfg]` is not supported yet",
            );
        }
        ast::Meta::CfgAttrMeta(_) => {
            let message = "`#[cfg_attr]` is not supported yet";
            return sink.error(range, Code::NotYetSupported, message);
        }
        // The `unsafe` keyword itself is gated by the token scan; the
        // attribute inside still has to pass the allowlist.
        ast::Meta::UnsafeMeta(meta) => {
            if let Some(inner) = meta.meta() {
                check_meta(&inner, range, target, options, sink);
            }
            return;
        }
        ast::Meta::PathMeta(meta) => (meta.path(), Shape::Word),
        ast::Meta::TokenTreeMeta(meta) => (meta.path(), Shape::List),
        ast::Meta::KeyValueMeta(meta) => (meta.path(), Shape::KeyValue),
    };
    let Some(path) = path else { return };

    let Some(name) = path.as_single_name_ref() else {
        let tool = path.first_segment().and_then(|segment| segment.name_ref());
        if !tool.is_some_and(|tool| INERT_TOOLS.contains(&tool.text())) {
            let message = format!("attribute `{path}` is not supported in Bluing");
            sink.error(range, Code::Attribute, message);
        }
        return;
    };
    let name = name.text();
    let allowed: &[Shape] = match name {
        "allow" | "warn" | "deny" | "forbid" | "expect" => &[Shape::List],
        // rustc only warns about `#[doc]`.
        "doc" => &[Shape::Word, Shape::KeyValue, Shape::List],
        "inline" => &[Shape::Word, Shape::List, Shape::KeyValue],
        "cold" => &[Shape::Word],
        "must_use" => &[Shape::Word, Shape::KeyValue],
        "deprecated" => &[Shape::Word, Shape::List, Shape::KeyValue],
        "derive" => {
            let on_adt = attr_parent(meta).is_some_and(|parent| {
                ast::Struct::can_cast(parent.kind())
                    || ast::Enum::can_cast(parent.kind())
                    || ast::Union::can_cast(parent.kind())
            });
            if !on_adt {
                let message = "`derive` may only be applied to structs, enums and unions";
                return sink.error(range, Code::Attribute, message);
            }
            &[Shape::List]
        }
        // Marks the variant `#[derive(Default)]` uses; the derive checks it.
        "default" => {
            if !attr_parent(meta).is_some_and(|parent| ast::Variant::can_cast(parent.kind())) {
                let message = "`#[default]` may only be used on enum variants";
                return sink.error(range, Code::Attribute, message);
            }
            &[Shape::Word]
        }
        "repr" => &[Shape::List],
        "lang" if options.library => &[Shape::KeyValue],
        // rustc's stability attribute, for items scripts may not name.
        "unstable" if options.library => &[Shape::List],
        // The wasm module `std`'s imports come from.
        "link" if options.library => &[Shape::List],
        "path" => {
            return sink.error(
                range,
                Code::NotYetSupported,
                "`#[path]` is not supported yet",
            );
        }
        _ => {
            let message = format!("attribute `{name}` is not supported in Bluing");
            return sink.error(range, Code::Attribute, message);
        }
    };
    if !allowed.contains(&shape) {
        return sink.error(
            range,
            Code::Attribute,
            format!("malformed `{name}` attribute"),
        );
    }
    if !target::accepts(name, target) {
        let message = if target == Target::Param {
            "allow, cfg, cfg_attr, deny, expect, forbid, and warn are the only allowed built-in \
             attributes in function parameters"
                .to_owned()
        } else {
            format!(
                "`#[{name}]` attribute cannot be used on {}",
                target::describe(target)
            )
        };
        return sink.error(range, Code::Attribute, message);
    }
    match (name, meta) {
        ("derive", ast::Meta::TokenTreeMeta(meta)) => check_derive(meta, range, sink),
        ("repr", ast::Meta::TokenTreeMeta(meta)) => check_repr(meta, range, sink),
        _ => input::check(name, meta, range, sink),
    }
}

/// The item an attribute is on.
fn attr_parent(meta: &ast::Meta) -> Option<ra_ap_syntax::SyntaxNode> {
    meta.syntax()
        .ancestors()
        .find_map(ast::Attr::cast)?
        .syntax()
        .parent()
}

/// The plain tokens inside `#[name(...)]`, without delimiters and whitespace.
/// Returns `None` if the list contains a nested group.
fn list_tokens(meta: &ast::TokenTreeMeta) -> Option<Vec<(SyntaxKind, String)>> {
    let tree = meta.token_tree()?;
    let mut tokens = Vec::new();
    for element in tree.syntax().children_with_tokens() {
        match element {
            NodeOrToken::Node(_) => return None,
            NodeOrToken::Token(token) => match token.kind() {
                SyntaxKind::L_PAREN | SyntaxKind::R_PAREN | SyntaxKind::WHITESPACE => {}
                kind => tokens.push((kind, token.text().to_owned())),
            },
        }
    }
    Some(tokens)
}

fn check_derive(meta: &ast::TokenTreeMeta, range: TextRange, sink: &mut Sink<'_>) {
    let tokens = list_tokens(meta).filter(|tokens| {
        tokens
            .iter()
            .all(|(kind, _)| matches!(kind, SyntaxKind::IDENT | SyntaxKind::COMMA))
    });
    let Some(tokens) = tokens else {
        let message = "only plain derive names are supported yet";
        return sink.error(range, Code::NotYetSupported, message);
    };
    for (kind, text) in &tokens {
        if *kind == SyntaxKind::IDENT && !BUILTIN_DERIVES.contains(&text.as_str()) {
            let message =
                format!("`derive({text})` is not supported: Bluing only has the built-in derives");
            sink.error(range, Code::Attribute, message);
        }
    }
}

fn check_repr(meta: &ast::TokenTreeMeta, range: TextRange, sink: &mut Sink<'_>) {
    let supported = match list_tokens(meta).as_deref() {
        Some([(SyntaxKind::IDENT, text)]) => text == "C" || text == "transparent",
        // `repr()` changes nothing (rustc warns).
        Some([]) => return,
        _ => false,
    };
    if !supported {
        let message = "only `repr(C)` and `repr(transparent)` are supported in Bluing";
        sink.error(range, Code::Attribute, message);
        return;
    }
    // `transparent` with any other hint, even another `transparent`
    // (E0692), reported once, at the first `transparent`.
    let Some(item) = attr_parent(&ast::Meta::TokenTreeMeta(meta.clone())) else {
        return;
    };
    let reprs: Vec<ast::TokenTreeMeta> = item
        .children()
        .filter_map(ast::Attr::cast)
        .filter_map(|attr| match attr.meta()? {
            ast::Meta::TokenTreeMeta(meta)
                if meta.path()?.as_single_name_ref()?.text() == "repr" =>
            {
                Some(meta)
            }
            _ => None,
        })
        .collect();
    let is_transparent = |meta: &ast::TokenTreeMeta| matches!(list_tokens(meta).as_deref(), Some([(SyntaxKind::IDENT, text)]) if text == "transparent");
    if reprs.len() > 1 && reprs.iter().find(|meta| is_transparent(meta)) == Some(meta) {
        let what = if ast::Enum::can_cast(item.kind()) {
            "enum"
        } else {
            "struct"
        };
        let message = format!("transparent {what} cannot have other repr hints");
        sink.error(range, Code::Attribute, message);
    }
}
