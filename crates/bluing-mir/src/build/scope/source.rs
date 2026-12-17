//! Source scopes, as rustc's MIR building makes them: one where the lint
//! levels change (an expression, statement, arm or parameter inside a node
//! with lint level attributes), and one for the variables each `let`,
//! `if let` or pattern binds, from where they are visible.

use bluing_base::TextRange;
use bluing_hir::lint::LintScopeId;

use crate::build::Builder;
use crate::mir::{SourceInfo, SourceScope, SourceScopeData};
use crate::thir::LintLevel;

impl Builder<'_, '_> {
    /// `range` in the current source scope.
    pub(in crate::build) fn source_info(&self, range: TextRange) -> SourceInfo {
        SourceInfo {
            range,
            scope: self.source_scope,
        }
    }

    /// A new source scope inside the current one, with the lint levels of
    /// `lint_level`.
    pub(in crate::build) fn new_source_scope(
        &mut self,
        range: TextRange,
        lint_level: LintLevel,
    ) -> SourceScope {
        let parent = self.source_scope;
        let lint_root = match lint_level {
            LintLevel::Explicit(root) => root,
            LintLevel::Inherited => self.source_scopes[parent.index()].lint_root,
        };
        let scope = SourceScope(self.source_scopes.len() as u32);
        self.source_scopes.push(SourceScopeData {
            range,
            parent: Some(parent),
            lint_root,
        });
        scope
    }

    /// Enters a new source scope if the lint levels at `current` (a node's
    /// lint root) differ from those at `parent`.
    pub(in crate::build) fn maybe_new_source_scope(
        &mut self,
        range: TextRange,
        current: Option<LintScopeId>,
        parent: Option<LintScopeId>,
    ) {
        if current != parent {
            self.source_scope = self.new_source_scope(range, LintLevel::Explicit(current));
        }
    }

    /// The lint root of the current source scope.
    pub(in crate::build) fn current_lint_root(&self) -> Option<LintScopeId> {
        self.source_scopes[self.source_scope.index()].lint_root
    }
}
