//! Lint level attributes: `allow`, `expect`, `warn`, `deny` and `forbid`,
//! each a list of lint names, optionally ending in `reason = "..."`.

use bluing_base::Code;
use bluing_base::lint::{Level, LintName};
use ra_ap_syntax::{AstNode, SyntaxElement, SyntaxKind, TextRange, ast};

use super::input::list_items;
use crate::Sink;

/// A well-formed lint level attribute.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LintAttr {
    pub level: Level,
    /// The names it sets the level of, in order.
    pub names: Vec<LintAttrName>,
    /// The whole attribute.
    pub range: TextRange,
}

/// A name in a lint level attribute.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LintAttrName {
    pub name: LintName,
    /// As written, without spaces.
    pub path: String,
    pub range: TextRange,
}

/// A problem in a lint level attribute.
enum Malformed {
    /// Not a list of paths with an optional trailing `reason`: E0452.
    Input(TextRange),
    /// A lint of a tool rustc does not know: E0710.
    UnknownTool { range: TextRange, path: String },
}

/// The lint level attribute `attr`, if it is one and well-formed.
pub fn lint_attr(attr: &ast::Attr) -> Option<LintAttr> {
    parse(attr).and_then(Result::ok)
}

/// Reports what is wrong with the lint level attribute `meta` (which has a
/// list), and `deny` or `forbid` of lints Bluing does not implement, which
/// would reject code Bluing accepts.
pub(super) fn check(attr: &ast::Attr, sink: &mut Sink<'_>) {
    match parse(attr) {
        None => {}
        Some(Err(Malformed::Input(range))) => {
            sink.error(range, Code::Attribute, "malformed lint attribute input");
        }
        Some(Err(Malformed::UnknownTool { range, path })) => {
            let tool = path.split("::").next().unwrap_or_default();
            let message = format!("unknown tool name `{tool}` found in scoped lint: `{path}`");
            sink.error(range, Code::Attribute, message);
        }
        Some(Ok(lint_attr)) => {
            if matches!(lint_attr.level, Level::Deny | Level::Forbid) {
                for name in &lint_attr.names {
                    if !name.name.is_implemented() {
                        let message = format!(
                            "`{}({})` is not supported yet: Bluing does not check all of `{}`",
                            lint_attr.level.as_str(),
                            name.path,
                            name.path
                        );
                        sink.error(name.range, Code::NotYetSupported, message);
                    }
                }
            }
        }
    }
}

/// `None` if `attr` is not a lint level attribute with a list.
fn parse(attr: &ast::Attr) -> Option<Result<LintAttr, Malformed>> {
    let meta = attr.meta()?;
    let level = Level::from_attr_name(meta.path()?.as_single_name_ref()?.text())?;
    let ast::Meta::TokenTreeMeta(list) = meta else {
        return None;
    };
    let mut items = list_items(&list);
    // A trailing `reason = "..."`.
    if let Some(last) = items.last()
        && is_word(last.first(), "reason")
        && last.len() > 1
    {
        match last.as_slice() {
            [_, eq, value] if eq.kind() == SyntaxKind::EQ && value.kind() == SyntaxKind::STRING => {
                items.pop();
            }
            _ => return Some(Err(Malformed::Input(item_range(last)))),
        }
    }
    let mut names = Vec::new();
    for item in &items {
        let range = item_range(item);
        let Some(segments) = path_segments(item) else {
            return Some(Err(Malformed::Input(range)));
        };
        let path = segments.join("::");
        let name = LintName::classify(&segments.iter().map(String::as_str).collect::<Vec<_>>());
        if name == LintName::UnknownTool {
            return Some(Err(Malformed::UnknownTool { range, path }));
        }
        names.push(LintAttrName { name, path, range });
    }
    Some(Ok(LintAttr {
        level,
        names,
        range: attr.syntax().text_range(),
    }))
}

fn is_word(element: Option<&SyntaxElement>, word: &str) -> bool {
    element.is_some_and(|element| {
        element.kind() == SyntaxKind::IDENT
            && element.as_token().is_some_and(|token| token.text() == word)
    })
}

fn item_range(item: &[SyntaxElement]) -> TextRange {
    match (item.first(), item.last()) {
        (Some(first), Some(last)) => first.text_range().cover(last.text_range()),
        _ => TextRange::default(),
    }
}

/// The segments of a path made of identifiers and `::` (two `:` tokens in
/// a token tree); a leading `::` makes rustc's `{{root}}` tool. `None` for
/// anything else.
fn path_segments(item: &[SyntaxElement]) -> Option<Vec<String>> {
    let mut segments = Vec::new();
    let mut tokens = item.iter().peekable();
    if item
        .first()
        .is_some_and(|first| first.kind() == SyntaxKind::COLON)
    {
        separator(&mut tokens)?;
        segments.push("{{root}}".to_owned());
    }
    loop {
        let token = tokens.next()?.as_token()?.clone();
        if token.kind() != SyntaxKind::IDENT {
            return None;
        }
        segments.push(token.text().to_owned());
        if tokens.peek().is_none() {
            return Some(segments);
        }
        separator(&mut tokens)?;
    }
}

/// Consumes `::`.
fn separator<'a>(tokens: &mut impl Iterator<Item = &'a SyntaxElement>) -> Option<()> {
    for _ in 0..2 {
        if tokens.next()?.kind() != SyntaxKind::COLON {
            return None;
        }
    }
    Some(())
}
