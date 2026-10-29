//! The lints Bluing implements, and what Bluing knows of rustc's other lint
//! names, for lint level attributes (`#[allow(...)]` and the others).
//!
//! A lint level attribute naming a lint Bluing does not implement changes
//! nothing Bluing reports, so `allow`, `warn` and `expect` of it are fine;
//! `deny` and `forbid` of it would make rustc reject code Bluing accepts,
//! and are not supported yet (see `bluing_hir::lint`).

use std::fmt;

/// A lint level, ordered as rustc orders them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Level {
    Allow,
    /// Allowed, and the lint is expected to fire: a warning
    /// ([`Lint::UnfulfilledLintExpectations`]) if it does not.
    Expect,
    Warn,
    Deny,
    /// Denied, and no attribute inside may change that.
    Forbid,
}

impl Level {
    /// The level an attribute named `name` sets.
    pub fn from_attr_name(name: &str) -> Option<Level> {
        Some(match name {
            "allow" => Level::Allow,
            "expect" => Level::Expect,
            "warn" => Level::Warn,
            "deny" => Level::Deny,
            "forbid" => Level::Forbid,
            _ => return None,
        })
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Level::Allow => "allow",
            Level::Expect => "expect",
            Level::Warn => "warn",
            Level::Deny => "deny",
            Level::Forbid => "forbid",
        }
    }
}

/// The lints Bluing implements, each as rustc 1.98 defines it for the 2024
/// edition (`tests/lints.rs` checks them against `rustc -W help`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Lint {
    /// `Self::Name` in a type, naming an associated type, where `Self` is
    /// an enum with a variant `Name`.
    AmbiguousAssociatedItems,
    /// An arithmetic operation sure to overflow (`255u8 + 1`), as rustc's
    /// constant propagation over runtime MIR finds it.
    ArithmeticOverflow,
    /// A binding in a pattern named like a unit variant of the matched
    /// enum (`match e { A => ... }` without `E::`).
    BindingsWithVariantName,
    /// A repeat count that uses its function's generic parameters, though
    /// its value does not depend on them (`[0; { let _: Option<&T>; 1 }]`).
    ConstEvaluatableUnchecked,
    /// A dereference of a null pointer (`*(0 as *const u8)`).
    DerefNullptr,
    /// An attribute in a form rustc once accepted (`#[inline = ".."]`).
    IllFormedAttributeInput,
    /// A shared reference cast to a mutable raw pointer and written
    /// through, or to a pointer to more than its allocation.
    InvalidReferenceCasting,
    /// A default of a function's or impl's type parameter.
    InvalidTypeParamDefault,
    /// Lifetime arguments written for a function that has late-bound
    /// lifetimes, where rustc ignores them rather than rejecting them: in a
    /// method call, or matching its early-bound lifetimes in number.
    LateBoundLifetimeArguments,
    /// A constant or static whose evaluation takes over 2,000,000 steps
    /// (loop iterations and calls).
    LongRunningConstEval,
    /// A literal out of its type's range.
    OverflowingLiterals,
    /// A `mut` parameter of a trait method without a body.
    PatternsInFnsWithoutBody,
    /// A reference to a mutable static.
    StaticMutRefs,
    /// A Unicode character that changes the direction of text, in a
    /// comment.
    TextDirectionCodepointInComment,
    /// A Unicode character that changes the direction of text, in a
    /// literal.
    TextDirectionCodepointInLiteral,
    /// An operation sure to panic (an index out of bounds, a division by
    /// zero), as rustc's constant propagation over runtime MIR finds it.
    UnconditionalPanic,
    /// An `#[expect(lint)]` whose lint did not fire.
    UnfulfilledLintExpectations,
    /// A static whose type has no values.
    UninhabitedStatic,
    /// A `mut` variable never mutated, as rustc's borrow checker finds it.
    UnusedMut,
}

impl Lint {
    pub const ALL: [Lint; 19] = [
        Lint::AmbiguousAssociatedItems,
        Lint::ArithmeticOverflow,
        Lint::BindingsWithVariantName,
        Lint::ConstEvaluatableUnchecked,
        Lint::DerefNullptr,
        Lint::IllFormedAttributeInput,
        Lint::InvalidReferenceCasting,
        Lint::InvalidTypeParamDefault,
        Lint::LateBoundLifetimeArguments,
        Lint::LongRunningConstEval,
        Lint::OverflowingLiterals,
        Lint::PatternsInFnsWithoutBody,
        Lint::StaticMutRefs,
        Lint::TextDirectionCodepointInComment,
        Lint::TextDirectionCodepointInLiteral,
        Lint::UnconditionalPanic,
        Lint::UnfulfilledLintExpectations,
        Lint::UninhabitedStatic,
        Lint::UnusedMut,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Lint::AmbiguousAssociatedItems => "ambiguous_associated_items",
            Lint::ArithmeticOverflow => "arithmetic_overflow",
            Lint::BindingsWithVariantName => "bindings_with_variant_name",
            Lint::ConstEvaluatableUnchecked => "const_evaluatable_unchecked",
            Lint::DerefNullptr => "deref_nullptr",
            Lint::IllFormedAttributeInput => "ill_formed_attribute_input",
            Lint::InvalidReferenceCasting => "invalid_reference_casting",
            Lint::InvalidTypeParamDefault => "invalid_type_param_default",
            Lint::LateBoundLifetimeArguments => "late_bound_lifetime_arguments",
            Lint::LongRunningConstEval => "long_running_const_eval",
            Lint::OverflowingLiterals => "overflowing_literals",
            Lint::PatternsInFnsWithoutBody => "patterns_in_fns_without_body",
            Lint::StaticMutRefs => "static_mut_refs",
            Lint::TextDirectionCodepointInComment => "text_direction_codepoint_in_comment",
            Lint::TextDirectionCodepointInLiteral => "text_direction_codepoint_in_literal",
            Lint::UnconditionalPanic => "unconditional_panic",
            Lint::UnfulfilledLintExpectations => "unfulfilled_lint_expectations",
            Lint::UninhabitedStatic => "uninhabited_static",
            Lint::UnusedMut => "unused_mut",
        }
    }

    /// The level where no attribute sets one.
    pub fn default_level(self) -> Level {
        match self {
            Lint::ConstEvaluatableUnchecked
            | Lint::LateBoundLifetimeArguments
            | Lint::UnfulfilledLintExpectations
            | Lint::UnusedMut => Level::Warn,
            _ => Level::Deny,
        }
    }

    /// The lint groups it is in, besides `warnings`.
    pub fn groups(self) -> &'static [&'static str] {
        match self {
            Lint::AmbiguousAssociatedItems
            | Lint::ConstEvaluatableUnchecked
            | Lint::IllFormedAttributeInput
            | Lint::InvalidTypeParamDefault
            | Lint::LateBoundLifetimeArguments
            | Lint::PatternsInFnsWithoutBody
            | Lint::UninhabitedStatic => &["future_incompatible"],
            Lint::StaticMutRefs => &["rust_2024_compatibility"],
            Lint::UnusedMut => &["unused"],
            _ => &[],
        }
    }

    /// Whether rustc reports it for the whole crate (from its lexer), so
    /// that only the crate's own attributes set its level.
    pub fn is_crate_level(self) -> bool {
        matches!(
            self,
            Lint::TextDirectionCodepointInComment | Lint::TextDirectionCodepointInLiteral
        )
    }

    fn from_name(name: &str) -> Option<Lint> {
        Lint::ALL.into_iter().find(|lint| lint.name() == name)
    }
}

impl fmt::Display for Lint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// rustc's lint groups, but `warnings`.
pub const GROUPS: &[&str] = &[
    "deprecated_safe",
    "future_incompatible",
    "keyword_idents",
    "let_underscore",
    "nonstandard_style",
    "refining_impl_trait",
    "rust_2018_compatibility",
    "rust_2018_idioms",
    "rust_2021_compatibility",
    "rust_2024_compatibility",
    "unknown_or_malformed_diagnostic_attributes",
    "unused",
];

/// The old names of the lints Bluing implements, which rustc still accepts
/// (with a warning).
const RENAMED: &[(&str, Lint)] = &[("static_mut_ref", Lint::StaticMutRefs)];

/// The tools whose lints rustc knows to ignore: `#[allow(clippy::x)]`
/// changes nothing when Clippy is not running.
const LINT_TOOLS: &[&str] = &[
    "clippy",
    "diagnostic",
    "miri",
    "rust_analyzer",
    "rustc",
    "rustdoc",
    "rustfmt",
];

/// What a name in a lint level attribute stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LintName {
    /// A lint Bluing implements, by its name or an old one.
    Lint(Lint),
    /// One of rustc's lint groups.
    Group(&'static str),
    /// The `warnings` group: every lint whose level is `warn`.
    Warnings,
    /// A lint of a tool rustc knows (`clippy::...`), which rustc ignores.
    Tool,
    /// A lint of a tool rustc does not know (E0710).
    UnknownTool,
    /// A name of something else: one of rustc's lints Bluing does not
    /// implement, or no lint at all.
    Other,
}

impl LintName {
    /// Classifies `segments`, the path written in the attribute.
    pub fn classify(segments: &[&str]) -> LintName {
        match segments {
            [name] => {
                if *name == "warnings" {
                    LintName::Warnings
                } else if let Some(lint) = Lint::from_name(name) {
                    LintName::Lint(lint)
                } else if let Some(&(_, lint)) = RENAMED.iter().find(|(old, _)| old == name) {
                    LintName::Lint(lint)
                } else if let Some(group) = GROUPS.iter().find(|group| *group == name) {
                    LintName::Group(group)
                } else {
                    LintName::Other
                }
            }
            [tool, _, ..] if LINT_TOOLS.contains(tool) => LintName::Tool,
            _ => LintName::UnknownTool,
        }
    }

    /// The lints Bluing implements that the name covers.
    pub fn lints(self) -> Vec<Lint> {
        match self {
            LintName::Lint(lint) => vec![lint],
            LintName::Group(group) => Lint::ALL
                .into_iter()
                .filter(|lint| lint.groups().contains(&group))
                .collect(),
            LintName::Warnings | LintName::Tool | LintName::UnknownTool | LintName::Other => {
                Vec::new()
            }
        }
    }

    /// Whether Bluing reports everything the name covers, so that denying
    /// it rejects what rustc rejects.
    pub fn is_implemented(self) -> bool {
        match self {
            LintName::Lint(_) | LintName::Tool => true,
            // Groups hold lints Bluing does not implement.
            LintName::Group(_) | LintName::Warnings | LintName::UnknownTool | LintName::Other => {
                false
            }
        }
    }
}
