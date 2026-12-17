use std::fmt;

use text_size::TextRange;

use crate::FileId;
use crate::lint::Lint;

/// What kind of problem a [`Diagnostic`] reports. Every error the compiler
/// can produce has a code here, so the full list lives in one place.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Code {
    /// The source is not valid Rust syntax.
    Syntax,
    /// `unsafe` used in a package that has not opted in.
    Unsafe,
    /// Foreign function interface: `extern` blocks, ABIs on functions or
    /// function pointer types. Bluing never supports these.
    Ffi,
    /// Inline assembly (`asm!` and friends). Bluing never supports these.
    InlineAsm,
    /// `macro_rules!` definitions, which Bluing does not support yet.
    MacroRules,
    /// An attribute outside Bluing's allowlist.
    Attribute,
    /// Valid Rust that the compiler does not handle yet.
    NotYetSupported,
    /// Rust that Bluing deliberately leaves out (`extern crate`, and unstable
    /// features such as `macro` items, negative impls and specialization).
    Unsupported,
    /// A `mod foo;` whose file is missing, or present in two places.
    ModuleFile,
    /// A name or path that does not resolve.
    Unresolved,
    /// A name that resolves to more than one definition.
    Ambiguous,
    /// A path that names something not visible from where it is written.
    Private,
    /// A name defined or imported twice in the same namespace of a module.
    Duplicate,
    /// A path that resolves, but to the wrong kind of item (for example a
    /// struct where a trait is required).
    WrongKind,
    /// A lifetime that is not declared.
    UndeclaredLifetime,
    /// An invalid visibility: `pub(in path)` naming a non-ancestor, a
    /// qualifier where none is allowed, or a re-export wider than its item.
    Visibility,
    /// Misplaced control flow: `break` or `continue` outside a loop, `break`
    /// with a value out of `while`, `return` outside a function, ...
    Control,
    /// The wrong number of generic arguments, or generic arguments where
    /// none are allowed (E0107, ...); lifetime arguments for a function
    /// with late-bound lifetimes (E0794).
    GenericArgs,
    /// A reference or path without a lifetime where one cannot be elided.
    MissingLifetime,
    /// `_` in an item signature.
    Placeholder,
    /// A definition that depends on itself, such as type aliases that expand
    /// to each other.
    Cycle,
    /// An `impl` that is not allowed for its type, such as an inherent impl
    /// for a primitive or for a type from another crate.
    Coherence,
    /// Types that do not match.
    TypeMismatch,
    /// A literal or constant that does not fit its type.
    Overflow,
    /// A type or lifetime parameter that an item never uses.
    UnusedParam,
    /// A call with the wrong number of arguments.
    ArgCount,
    /// A type that cannot be inferred: type annotations are needed.
    Inference,
    /// An operator, index or dereference that a type does not support.
    Operator,
    /// An assignment to something that is not a place (a variable, field, index or dereference).
    Place,
    /// A struct literal or pattern that leaves out fields.
    MissingFields,
    /// A value whose type has no size known at compile time, where one is required.
    Unsized,
    /// An operation that is only allowed in an `unsafe` block or function: using a mutable static, dereferencing a raw pointer, calling an `unsafe` function.
    RequiresUnsafe,
    /// What one of rustc's lints reports (an error at `deny` or `forbid`,
    /// a warning at `warn`), such as a reference to a mutable static.
    Lint,
    /// An invalid pattern: an empty range, `..` where it is not allowed, a
    /// binding missing from some alternatives of an or-pattern, `mut` or
    /// `ref` where the default binding mode forbids it, ...
    Pattern,
    /// Patterns that do not cover every value: a `match` without a case for
    /// some value, or a refutable pattern where only an irrefutable one is
    /// allowed (`let`, function parameters).
    NonExhaustive,
    /// A trait bound that does not hold: a type that does not implement a
    /// trait an item requires.
    TraitBound,
    /// An impl of a trait that does not match the trait: missing or extra
    /// items, or items whose signatures differ from the trait's.
    TraitImpl,
    /// An `as` cast between types it cannot convert.
    Cast,
    /// What a constant context (a constant, static or `const fn`) may not
    /// do: call a function that is not `const`, use a trait's methods,
    /// compare pointers, drop a value whose destructor may not be `const`.
    NonConst,
    /// A constant or static whose evaluation fails: it overflows, divides
    /// by zero, indexes out of bounds, or ends in an invalid value.
    ConstEval,
    /// Generic functions that instantiate each other without end, past
    /// the recursion limit (`fn f<T>() { f::<Option<T>>() }`).
    RecursionLimit,
    /// Values of a type bigger than wasm32 can address, which code
    /// generation would have to lay out.
    TooBig,
    /// A binary crate without a `main` function in its root (E0601).
    NoMain,
    /// A `main` function of the wrong kind: with parameters, generics, a
    /// `where` clause, `unsafe` or `async` (E0580, E0131, E0646, E0752).
    MainSignature,
    /// A use of a value after it was moved out of, on some path to the use
    /// (E0382).
    Moved,
    /// A use of a variable, or a part of one, that may not have been
    /// initialized (E0381).
    Uninitialized,
    /// A move out of what cannot be moved out of: from behind a reference
    /// or pointer (E0507), out of an array or slice by index (E0508).
    MoveOut,
    /// A write to what is not mutable: assigning twice to an immutable
    /// variable (E0384), assigning through or to what is not mutable
    /// (E0594), borrowing it mutably (E0596).
    Mutability,
}

impl Code {
    pub const ALL: [Code; 48] = [
        Code::Syntax,
        Code::Unsafe,
        Code::Ffi,
        Code::InlineAsm,
        Code::MacroRules,
        Code::Attribute,
        Code::NotYetSupported,
        Code::Unsupported,
        Code::ModuleFile,
        Code::Unresolved,
        Code::Ambiguous,
        Code::Private,
        Code::Duplicate,
        Code::WrongKind,
        Code::UndeclaredLifetime,
        Code::Visibility,
        Code::Control,
        Code::GenericArgs,
        Code::MissingLifetime,
        Code::Placeholder,
        Code::Cycle,
        Code::Coherence,
        Code::TypeMismatch,
        Code::Overflow,
        Code::UnusedParam,
        Code::ArgCount,
        Code::Inference,
        Code::Operator,
        Code::Place,
        Code::MissingFields,
        Code::Unsized,
        Code::RequiresUnsafe,
        Code::Lint,
        Code::Pattern,
        Code::NonExhaustive,
        Code::TraitBound,
        Code::TraitImpl,
        Code::Cast,
        Code::NonConst,
        Code::ConstEval,
        Code::RecursionLimit,
        Code::TooBig,
        Code::NoMain,
        Code::MainSignature,
        Code::Moved,
        Code::Uninitialized,
        Code::MoveOut,
        Code::Mutability,
    ];

    /// The code whose [`Code::as_str`] is `name`.
    pub fn from_name(name: &str) -> Option<Code> {
        Code::ALL.into_iter().find(|code| code.as_str() == name)
    }

    /// Short stable name, shown as `error[name]` and usable in tests.
    pub fn as_str(self) -> &'static str {
        match self {
            Code::Syntax => "syntax",
            Code::Unsafe => "unsafe",
            Code::Ffi => "ffi",
            Code::InlineAsm => "inline-asm",
            Code::MacroRules => "macro-rules",
            Code::Attribute => "attribute",
            Code::NotYetSupported => "not-yet-supported",
            Code::Unsupported => "unsupported",
            Code::ModuleFile => "module-file",
            Code::Unresolved => "unresolved",
            Code::Ambiguous => "ambiguous",
            Code::Private => "private",
            Code::Duplicate => "duplicate",
            Code::WrongKind => "wrong-kind",
            Code::UndeclaredLifetime => "undeclared-lifetime",
            Code::Visibility => "visibility",
            Code::Control => "control",
            Code::GenericArgs => "generic-args",
            Code::MissingLifetime => "missing-lifetime",
            Code::Placeholder => "placeholder",
            Code::Cycle => "cycle",
            Code::Coherence => "coherence",
            Code::TypeMismatch => "type-mismatch",
            Code::Overflow => "overflow",
            Code::UnusedParam => "unused-param",
            Code::ArgCount => "arg-count",
            Code::Inference => "inference",
            Code::Operator => "operator",
            Code::Place => "place",
            Code::MissingFields => "missing-fields",
            Code::Unsized => "unsized",
            Code::RequiresUnsafe => "requires-unsafe",
            Code::Lint => "lint",
            Code::Pattern => "pattern",
            Code::NonExhaustive => "non-exhaustive",
            Code::TraitBound => "trait-bound",
            Code::TraitImpl => "trait-impl",
            Code::Cast => "cast",
            Code::NonConst => "non-const",
            Code::ConstEval => "const-eval",
            Code::RecursionLimit => "recursion-limit",
            Code::TooBig => "too-big",
            Code::NoMain => "no-main",
            Code::MainSignature => "main-signature",
            Code::Moved => "moved",
            Code::Uninitialized => "uninitialized",
            Code::MoveOut => "move-out",
            Code::Mutability => "mutability",
        }
    }
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// How serious a [`Diagnostic`] is: errors stop compilation, warnings
/// (lints at `warn`) do not.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Severity {
    Error,
    Warning,
}

/// A problem found in Bluing source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub file: FileId,
    /// Byte range in the file's text.
    pub range: TextRange,
    pub code: Code,
    pub message: String,
    pub severity: Severity,
    /// The lint that reports it, whose level where it is decides whether
    /// it is reported and how.
    pub lint: Option<Lint>,
    /// Where the lint's level is taken from, when not where the diagnostic
    /// is (rustc's lint node): a lint constant evaluation reports in a
    /// function it calls takes the level of the evaluated constant.
    pub lint_node: Option<(FileId, TextRange)>,
}

impl Diagnostic {
    /// An error.
    pub fn new(file: FileId, range: TextRange, code: Code, message: impl Into<String>) -> Self {
        Diagnostic {
            file,
            range,
            code,
            message: message.into(),
            severity: Severity::Error,
            lint: None,
            lint_node: None,
        }
    }

    /// What `lint` reports at `range`, before its level there is known.
    pub fn lint(file: FileId, range: TextRange, lint: Lint, message: impl Into<String>) -> Self {
        Diagnostic {
            lint: Some(lint),
            ..Diagnostic::new(file, range, Code::Lint, message)
        }
    }

    pub fn is_error(&self) -> bool {
        self.severity == Severity::Error
    }
}

#[cfg(test)]
mod tests {
    use super::Code;

    /// Position in [`Code::ALL`]. Exhaustive, so adding a code without
    /// updating `ALL` fails to compile here.
    fn ordinal(code: Code) -> usize {
        match code {
            Code::Syntax => 0,
            Code::Unsafe => 1,
            Code::Ffi => 2,
            Code::InlineAsm => 3,
            Code::MacroRules => 4,
            Code::Attribute => 5,
            Code::NotYetSupported => 6,
            Code::Unsupported => 7,
            Code::ModuleFile => 8,
            Code::Unresolved => 9,
            Code::Ambiguous => 10,
            Code::Private => 11,
            Code::Duplicate => 12,
            Code::WrongKind => 13,
            Code::UndeclaredLifetime => 14,
            Code::Visibility => 15,
            Code::Control => 16,
            Code::GenericArgs => 17,
            Code::MissingLifetime => 18,
            Code::Placeholder => 19,
            Code::Cycle => 20,
            Code::Coherence => 21,
            Code::TypeMismatch => 22,
            Code::Overflow => 23,
            Code::UnusedParam => 24,
            Code::ArgCount => 25,
            Code::Inference => 26,
            Code::Operator => 27,
            Code::Place => 28,
            Code::MissingFields => 29,
            Code::Unsized => 30,
            Code::RequiresUnsafe => 31,
            Code::Lint => 32,
            Code::Pattern => 33,
            Code::NonExhaustive => 34,
            Code::TraitBound => 35,
            Code::TraitImpl => 36,
            Code::Cast => 37,
            Code::NonConst => 38,
            Code::ConstEval => 39,
            Code::RecursionLimit => 40,
            Code::TooBig => 41,
            Code::NoMain => 42,
            Code::MainSignature => 43,
            Code::Moved => 44,
            Code::Uninitialized => 45,
            Code::MoveOut => 46,
            Code::Mutability => 47,
        }
    }

    #[test]
    fn all_lists_every_code_once_and_names_round_trip() {
        for (index, &code) in Code::ALL.iter().enumerate() {
            assert_eq!(ordinal(code), index);
            assert_eq!(Code::from_name(code.as_str()), Some(code));
        }
    }
}
