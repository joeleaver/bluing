//! Reads the attributes the HIR records. The syntax checker has already
//! validated every attribute, so this only extracts their contents.

use bluing_syntax::ra_ap_syntax::{
    AstNode, AstToken, NodeOrToken, SyntaxKind, TextRange,
    ast::{self, HasAttrs},
};

use crate::Name;
use crate::hir::{InlineAttr, Repr};

/// The names inside every `#[derive(...)]` on `node`, with their ranges.
pub(crate) fn derives(node: &impl HasAttrs) -> Vec<(Name, TextRange)> {
    let mut names = Vec::new();
    for attr in node.attrs() {
        let Some(ast::Meta::TokenTreeMeta(meta)) = attr.meta() else {
            continue;
        };
        let is_derive = meta
            .path()
            .and_then(|path| path.as_single_name_ref())
            .is_some_and(|name| name.text() == "derive");
        let Some(tree) = meta.token_tree().filter(|_| is_derive) else {
            continue;
        };
        for element in tree.syntax().children_with_tokens() {
            if let NodeOrToken::Token(token) = element
                && token.kind() == SyntaxKind::IDENT
            {
                names.push((Name::new(token.text()), token.text_range()));
            }
        }
    }
    names
}

/// The range of every `#[default]` on `node`.
pub(crate) fn defaults(node: &impl HasAttrs) -> Vec<TextRange> {
    node.attrs()
        .filter(|attr| {
            matches!(attr.meta(), Some(ast::Meta::PathMeta(meta))
                if meta.path().and_then(|path| path.as_single_name_ref())
                    .is_some_and(|name| name.text() == "default"))
        })
        .map(|attr| attr.syntax().text_range())
        .collect()
}

/// The first `#[inline]` on `node` of a form rustc reads (`#[inline]`,
/// `#[inline(always)]`, `#[inline(never)]`): rustc keeps the outermost.
pub(crate) fn inline(node: &impl HasAttrs) -> InlineAttr {
    node.attrs()
        .find_map(|attr| match attr.meta()? {
            ast::Meta::PathMeta(meta) => {
                let name = meta.path()?.as_single_name_ref()?;
                (name.text() == "inline").then_some(InlineAttr::Hint)
            }
            ast::Meta::TokenTreeMeta(meta) => {
                let name = meta.path()?.as_single_name_ref()?;
                if name.text() != "inline" {
                    return None;
                }
                let words: Vec<String> = (meta.token_tree()?.syntax().children_with_tokens())
                    .filter_map(|element| element.into_token())
                    .filter(|token| token.kind() == SyntaxKind::IDENT)
                    .map(|token| token.text().to_owned())
                    .collect();
                match words.as_slice() {
                    [word] if word == "always" => Some(InlineAttr::Always),
                    [word] if word == "never" => Some(InlineAttr::Never),
                    _ => None,
                }
            }
            // `#[inline = ...]` is ill-formed, and ignored.
            _ => None,
        })
        .unwrap_or_default()
}

/// Every `#[lang = ...]` attribute on `node`: the item name, or the range of
/// an attribute whose value is not a plain string literal.
pub(crate) fn lang(node: &impl HasAttrs) -> Vec<Result<(Name, TextRange), TextRange>> {
    node.attrs()
        .filter_map(|attr| {
            let ast::Meta::KeyValueMeta(meta) = attr.meta()? else {
                return None;
            };
            let name = meta.path()?.as_single_name_ref()?;
            if name.text() != "lang" {
                return None;
            }
            let range = attr.syntax().text_range();
            let value = meta.expr().and_then(|expr| match expr {
                ast::Expr::Literal(literal) => match literal.kind() {
                    ast::LiteralKind::String(string) => string.value().ok().map(|v| v.into_owned()),
                    _ => None,
                },
                _ => None,
            });
            Some(value.map(|value| (Name::new(&value), range)).ok_or(range))
        })
        .collect()
}

/// The feature of every `#[unstable(feature = "...", ...)]` on `node`, or
/// the range of one without a `feature = "..."`.
pub(crate) fn unstable(node: &impl HasAttrs) -> Vec<Result<Name, TextRange>> {
    let mut features = Vec::new();
    for attr in node.attrs() {
        let Some(ast::Meta::TokenTreeMeta(meta)) = attr.meta() else {
            continue;
        };
        let is_unstable = meta
            .path()
            .and_then(|path| path.as_single_name_ref())
            .is_some_and(|name| name.text() == "unstable");
        let Some(tree) = meta.token_tree().filter(|_| is_unstable) else {
            continue;
        };
        // `feature`, `=`, then the string.
        let tokens: Vec<_> = (tree.syntax().children_with_tokens())
            .filter_map(NodeOrToken::into_token)
            .filter(|token| !token.kind().is_trivia())
            .collect();
        let feature = tokens.windows(3).find_map(|window| {
            let [name, eq, value] = window else {
                return None;
            };
            let found = name.text() == "feature"
                && eq.kind() == SyntaxKind::EQ
                && value.kind() == SyntaxKind::STRING;
            found.then(|| ast::String::cast(value.clone()))?
        });
        let feature = feature.and_then(|string| string.value().ok().map(|v| Name::new(&v)));
        features.push(feature.ok_or(attr.syntax().text_range()));
    }
    features
}

/// The `repr` hints on `node`.
pub(crate) fn repr(node: &impl HasAttrs) -> Repr {
    let mut repr = Repr::default();
    for attr in node.attrs() {
        let Some(ast::Meta::TokenTreeMeta(meta)) = attr.meta() else {
            continue;
        };
        let is_repr = meta
            .path()
            .and_then(|path| path.as_single_name_ref())
            .is_some_and(|name| name.text() == "repr");
        let Some(tree) = meta.token_tree().filter(|_| is_repr) else {
            continue;
        };
        repr.range.get_or_insert(attr.syntax().text_range());
        for element in tree.syntax().children_with_tokens() {
            if let NodeOrToken::Token(token) = element {
                match token.text() {
                    "C" => repr.c = true,
                    "transparent" => repr.transparent = true,
                    _ => {}
                }
            }
        }
    }
    repr
}

/// The module of `#[link(wasm_import_module = "...")]` on `node`, which
/// the syntax check validated.
pub(crate) fn wasm_import_module(node: &impl HasAttrs) -> Option<String> {
    node.attrs().find_map(|attr| {
        let ast::Meta::TokenTreeMeta(meta) = attr.meta()? else {
            return None;
        };
        let name = meta.path()?.as_single_name_ref()?;
        if name.text() != "link" {
            return None;
        }
        let tokens: Vec<_> = (meta.token_tree()?.syntax().children_with_tokens())
            .filter_map(NodeOrToken::into_token)
            .filter(|token| !token.kind().is_trivia())
            .collect();
        let position = tokens
            .iter()
            .position(|token| token.text() == "wasm_import_module")?;
        let string = ast::String::cast(tokens.get(position + 2)?.clone())?;
        Some(string.value().ok()?.into_owned())
    })
}
