//! What goes inside the attributes Bluing allows, as rustc 1.98 checks it:
//! malformed input is an error (E0539 and friends), but `#[inline = ..]`,
//! which rustc once accepted, is the `ill_formed_attribute_input` lint.

use bluing_base::Code;
use bluing_base::lint::Lint;
use ra_ap_syntax::{AstNode, SyntaxElement, SyntaxKind, TextRange, ast};

use crate::Sink;

/// `doc(...)` forms that are unstable.
const UNSTABLE_DOC: &[&str] = &[
    "attribute",
    "auto_cfg",
    "cfg",
    "fake_variadic",
    "keyword",
    "masked",
    "notable_trait",
    "search_unbox",
];

/// Checks the input of the attribute `name` (whose shape is allowed).
pub(super) fn check(name: &str, meta: &ast::Meta, range: TextRange, sink: &mut Sink<'_>) {
    let malformed = |sink: &mut Sink<'_>| {
        let message = format!("malformed `{name}` attribute input");
        sink.error(range, Code::Attribute, message);
    };
    match (name, meta) {
        ("inline", ast::Meta::TokenTreeMeta(list)) => {
            let items = list_items(list);
            let valid = matches!(items.as_slice(), [item] if is_word(item, "always") || is_word(item, "never"));
            if !valid {
                malformed(sink);
            }
        }
        ("inline", ast::Meta::KeyValueMeta(_)) => {
            let message = "valid forms for the attribute are `#[inline(always)]`, \
                           `#[inline(never)]`, and `#[inline]`";
            sink.lint(range, Lint::IllFormedAttributeInput, message);
        }
        ("must_use" | "deprecated", ast::Meta::KeyValueMeta(value)) => {
            if !is_string(value.expr()) {
                malformed(sink);
            }
        }
        ("deprecated", ast::Meta::TokenTreeMeta(list)) => check_deprecated(list, range, sink),
        // `std`'s only form: `link(wasm_import_module = "...")`.
        ("link", ast::Meta::TokenTreeMeta(list)) => {
            let valid = matches!(list_items(list).as_slice(), [item] if matches!(item.as_slice(),
                [key, eq, value] if key.as_token().is_some_and(|key| key.text() == "wasm_import_module")
                    && eq.kind() == SyntaxKind::EQ
                    && value.kind() == SyntaxKind::STRING));
            if !valid {
                malformed(sink);
            }
        }
        ("doc", ast::Meta::TokenTreeMeta(list)) => check_doc(list, range, sink),
        _ => {}
    }
}

/// `deprecated(since = "..", note = "..")`, each at most once.
fn check_deprecated(list: &ast::TokenTreeMeta, range: TextRange, sink: &mut Sink<'_>) {
    let mut seen = Vec::new();
    for item in list_items(list) {
        let key = match item.as_slice() {
            [key, eq, value]
                if key.kind() == SyntaxKind::IDENT
                    && eq.kind() == SyntaxKind::EQ
                    && value.kind() == SyntaxKind::STRING =>
            {
                key.as_token().map(|token| token.text().to_owned())
            }
            _ => None,
        };
        match key.as_deref() {
            Some("suggestion") => {
                let message = "suggestions on deprecated items are unstable";
                return sink.error(range, Code::Unsupported, message);
            }
            Some(key @ ("since" | "note")) if !seen.contains(&key.to_owned()) => {
                seen.push(key.to_owned());
            }
            _ => {
                return sink.error(
                    range,
                    Code::Attribute,
                    "malformed `deprecated` attribute input",
                );
            }
        }
    }
}

/// `doc(hidden)`, `doc(inline)` and `doc(no_inline)` are supported; rustc's
/// unstable forms are errors, and its other forms (which it checks in
/// detail) are not supported yet.
fn check_doc(list: &ast::TokenTreeMeta, range: TextRange, sink: &mut Sink<'_>) {
    for item in list_items(list) {
        let name = item
            .first()
            .and_then(SyntaxElement::as_token)
            .filter(|token| token.kind() == SyntaxKind::IDENT)
            .map(|token| token.text().to_owned());
        match name.as_deref() {
            Some(name) if UNSTABLE_DOC.contains(&name) => {
                let message = format!("`#[doc({name})]` is unstable");
                return sink.error(range, Code::Unsupported, message);
            }
            Some("hidden" | "inline" | "no_inline") if item.len() == 1 => {}
            _ => {
                let message = "this form of `#[doc(...)]` is not supported yet";
                return sink.error(range, Code::NotYetSupported, message);
            }
        }
    }
}

/// The top-level comma-separated items of an attribute's list, without
/// whitespace.
pub(super) fn list_items(list: &ast::TokenTreeMeta) -> Vec<Vec<SyntaxElement>> {
    let Some(tree) = list.token_tree() else {
        return Vec::new();
    };
    let mut items: Vec<Vec<SyntaxElement>> = vec![Vec::new()];
    for element in tree.syntax().children_with_tokens() {
        match element.kind() {
            SyntaxKind::L_PAREN | SyntaxKind::R_PAREN | SyntaxKind::WHITESPACE => {}
            SyntaxKind::COMMA => items.push(Vec::new()),
            _ => items.last_mut().expect("one item at least").push(element),
        }
    }
    if items.last().is_some_and(Vec::is_empty) {
        items.pop();
    }
    items
}

pub(super) fn is_word(item: &[SyntaxElement], word: &str) -> bool {
    matches!(item, [element] if element.as_token().is_some_and(|token| {
        token.kind() == SyntaxKind::IDENT && token.text() == word
    }))
}

fn is_string(expr: Option<ast::Expr>) -> bool {
    matches!(expr, Some(ast::Expr::Literal(literal)) if matches!(literal.kind(), ast::LiteralKind::String(_)))
}
