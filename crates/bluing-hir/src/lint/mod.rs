//! Lint levels: which lint level attributes apply where, and what each
//! lint's level is there. Every phase reports lints as diagnostics with a
//! [`Lint`](bluing_base::lint::Lint); [`LintLevels::apply`] then drops,
//! warns about or rejects each by its level where it is.

mod levels;
mod scopes;

pub use levels::LintLevels;
pub use scopes::{LintScope, LintScopeId, LintScopes};
