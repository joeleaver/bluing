//! Rejects the parts of Rust syntax that Bluing leaves out.

use bluing_base::Code;
use bluing_base::lint::Lint;
use ra_ap_syntax::{
    AstNode, NodeOrToken, SyntaxKind, SyntaxNode, SyntaxToken,
    ast::{self, HasGenericParams, HasName},
};

use crate::{Sink, attrs};

/// Per-crate switches for the subset check.
#[derive(Clone, Debug, Default)]
pub struct Options {
    /// Permit `unsafe`. Off by default: ordinary scripts never need it, and
    /// leaving it off keeps them deterministic and safe to hot-reload.
    pub allow_unsafe: bool,
    /// Library mode, used for Bluing's standard library: permits
    /// `#[lang = "..."]` attributes. Library crates also allow `unsafe`.
    pub library: bool,
}

const INLINE_ASM_MACROS: &[&str] = &["asm", "global_asm", "naked_asm"];

/// Whether `call` invokes one of the inline assembly macros.
pub fn is_inline_asm_call(call: &ast::MacroCall) -> bool {
    call.path()
        .and_then(|path| path.segment())
        .and_then(|segment| segment.name_ref())
        .is_some_and(|name| INLINE_ASM_MACROS.contains(&name.text()))
}

pub(crate) fn check(file: &ast::SourceFile, options: &Options, sink: &mut Sink<'_>) {
    let allow_unsafe = options.allow_unsafe || options.library;
    for element in file.syntax().descendants_with_tokens() {
        match element {
            // Scanning tokens rather than nodes catches every form of
            // `unsafe`: blocks, fns, impls, traits, extern blocks and
            // `#[unsafe(...)]` attributes, including inside macro calls.
            NodeOrToken::Token(token) => {
                if token.kind() == SyntaxKind::UNSAFE_KW && !allow_unsafe {
                    sink.error(
                        token.text_range(),
                        Code::Unsafe,
                        "`unsafe` is not enabled for this package",
                    );
                }
                check_text_direction(&token, sink);
            }
            NodeOrToken::Node(node) => check_node(node, options, sink),
        }
    }
}

/// Unicode characters that change the direction of text, which can make
/// code read differently from what it does (rustc's lexer reports them).
const TEXT_FLOW_CONTROL_CHARS: [char; 9] = [
    '\u{202A}', '\u{202B}', '\u{202C}', '\u{202D}', '\u{202E}', '\u{2066}', '\u{2067}', '\u{2068}',
    '\u{2069}',
];

/// Reports direction-changing characters in comments and literals (doc
/// comments count as literals, as in rustc).
fn check_text_direction(token: &SyntaxToken, sink: &mut Sink<'_>) {
    if !token.text().contains(TEXT_FLOW_CONTROL_CHARS) {
        return;
    }
    let lint = match token.kind() {
        SyntaxKind::COMMENT => Lint::TextDirectionCodepointInComment,
        SyntaxKind::OUTER_DOC_COMMENT
        | SyntaxKind::INNER_DOC_COMMENT
        | SyntaxKind::STRING
        | SyntaxKind::BYTE_STRING
        | SyntaxKind::C_STRING
        | SyntaxKind::CHAR
        | SyntaxKind::BYTE => Lint::TextDirectionCodepointInLiteral,
        _ => return,
    };
    let what = match token.kind() {
        SyntaxKind::COMMENT => "comment",
        SyntaxKind::OUTER_DOC_COMMENT | SyntaxKind::INNER_DOC_COMMENT => "doc comment",
        _ => "literal",
    };
    let message = format!("unicode codepoint changing visible direction of text present in {what}");
    sink.lint(token.text_range(), lint, message);
}

/// How a parameter of a function without a body is written.
enum ParamPattern {
    /// A name or `_`.
    Name,
    /// `mut name`.
    MutName,
    /// Any other pattern.
    Other,
}

fn param_pattern(pat: &ast::Pat) -> ParamPattern {
    match pat {
        ast::Pat::WildcardPat(_) => ParamPattern::Name,
        ast::Pat::IdentPat(ident) if ident.ref_token().is_none() && ident.pat().is_none() => {
            if ident.mut_token().is_some() {
                ParamPattern::MutName
            } else {
                ParamPattern::Name
            }
        }
        _ => ParamPattern::Other,
    }
}

/// Whether `abi` is that of an `extern` block, which library mode allows
/// for the functions `std` imports from the host: `unsafe extern "C"`
/// blocks of functions (collecting signatures checks their types).
/// Reports what else such a block has.
fn is_std_import_block(abi: &ast::Abi, sink: &mut Sink<'_>) -> bool {
    let Some(block) = abi.syntax().parent().and_then(ast::ExternBlock::cast) else {
        return false;
    };
    let is_c = abi
        .abi_string()
        .and_then(|string| string.value().ok().map(|value| value == "C"))
        .unwrap_or(false);
    if !is_c || block.unsafe_token().is_none() {
        let message = "`std` imports functions with `unsafe extern \"C\"` blocks only";
        sink.error(abi.syntax().text_range(), Code::Ffi, message);
        return true;
    }
    for item in block
        .extern_item_list()
        .into_iter()
        .flat_map(|list| list.extern_items())
    {
        let ast::ExternItem::Fn(function) = item else {
            let message = "`std` imports only functions";
            sink.error(item.syntax().text_range(), Code::Ffi, message);
            continue;
        };
        if function.generic_param_list().is_some() || function.body().is_some() {
            let message = "an imported function has no generics and no body";
            sink.error(function.syntax().text_range(), Code::Ffi, message);
        }
    }
    true
}

/// Parameters of trait methods without bodies are names: `mut name` is
/// rustc's `patterns_in_fns_without_body` lint, other patterns an error
/// (E0642). Other functions without bodies are syntax errors.
fn check_bodiless_params(params: Option<ast::ParamList>, sink: &mut Sink<'_>) {
    for pat in params
        .iter()
        .flat_map(|list| list.params())
        .filter_map(|param| param.pat())
    {
        let range = pat.syntax().text_range();
        match param_pattern(&pat) {
            ParamPattern::Name => {}
            ParamPattern::MutName => {
                let message = "patterns aren't allowed in functions without bodies";
                sink.lint(range, Lint::PatternsInFnsWithoutBody, message);
            }
            ParamPattern::Other => {
                let message = "patterns aren't allowed in functions without bodies";
                sink.error(range, Code::Pattern, message);
            }
        }
    }
}

fn check_node(node: SyntaxNode, options: &Options, sink: &mut Sink<'_>) {
    if let Some(abi) = ast::Abi::cast(node.clone()) {
        if !(options.library && is_std_import_block(&abi, sink)) {
            sink.error(
                abi.syntax().text_range(),
                Code::Ffi,
                "foreign function interfaces (`extern`) are not supported in Bluing",
            );
        }
    } else if let Some(rules) = ast::MacroRules::cast(node.clone()) {
        let range = rules.name().map_or(rules.syntax().text_range(), |name| {
            name.syntax().text_range()
        });
        sink.error(
            range,
            Code::MacroRules,
            "`macro_rules!` is not supported yet",
        );
    } else if let Some(call) = ast::MacroCall::cast(node.clone()) {
        if is_inline_asm_call(&call) {
            sink.error(
                call.syntax().text_range(),
                Code::InlineAsm,
                "inline assembly is not supported in Bluing",
            );
        }
    } else if let Some(function) = ast::Fn::cast(node.clone()) {
        if function.body().is_none() {
            check_bodiless_params(function.param_list(), sink);
        }
    } else if let Some(fn_ptr) = ast::FnPtrType::cast(node.clone()) {
        for param in fn_ptr.param_list().iter().flat_map(|list| list.params()) {
            if let Some(pat) = param.pat()
                && !matches!(param_pattern(&pat), ParamPattern::Name)
            {
                let message = "patterns aren't allowed in function pointer types";
                sink.error(pat.syntax().text_range(), Code::Pattern, message);
            }
        }
    } else if let Some(attr) = ast::Attr::cast(node.clone()) {
        attrs::check(&attr, options, sink);
    } else if let Some(comment) = ast::DocComment::cast(node) {
        attrs::check_doc_comment(&comment, sink);
    }
}
