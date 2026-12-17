//! Lint levels as rustc computes them: each scope's attributes apply in
//! order over the levels around it, a lint's level is the one set nearest
//! (or its default), and a lint at `warn` follows the `warnings` group.
//! Changing a forbidden lint's level is an error (E0453), but `deny`,
//! which is ignored.

use std::collections::BTreeMap;

use bluing_base::lint::{Level, Lint, LintName};
use bluing_base::{Code, Diagnostic, FileId, Severity, TextRange};

use super::scopes::{LintScopeId, LintScopes};

/// What a level is set for: a lint, or the `warnings` group.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Key {
    Lint(Lint),
    Warnings,
}

/// A level set by an attribute.
#[derive(Clone, Debug)]
struct Spec {
    level: Level,
    /// The name as written, for E0453.
    name: String,
    /// The expectation an `expect` level fulfills.
    expectation: Option<usize>,
}

/// An `#[expect(name)]`.
#[derive(Debug)]
struct Expectation {
    file: FileId,
    range: TextRange,
    /// Whether Bluing implements every lint the name covers; otherwise
    /// whether the expectation is fulfilled is unknown.
    known: bool,
    fulfilled: bool,
}

/// The lint levels of a crate: each scope's levels, with those around it.
#[derive(Default)]
pub struct LintLevels {
    pub scopes: LintScopes,
    specs: Vec<BTreeMap<Key, Spec>>,
    expectations: Vec<Expectation>,
}

impl LintLevels {
    /// The levels of `scopes`, and the errors in their attributes.
    pub(crate) fn new(scopes: LintScopes) -> (LintLevels, Vec<Diagnostic>) {
        let mut levels = LintLevels {
            specs: Vec::new(),
            scopes,
            expectations: Vec::new(),
        };
        let mut diagnostics = Vec::new();
        // A parent's levels are needed before its children's.
        let mut done: Vec<Option<BTreeMap<Key, Spec>>> = vec![None; levels.scopes.scopes.len()];
        for index in 0..levels.scopes.scopes.len() {
            levels.compute(LintScopeId(index as u32), &mut done, &mut diagnostics);
        }
        levels.specs = done
            .into_iter()
            .map(|specs| specs.expect("computed"))
            .collect();
        levels.unsupported_expectations(&mut diagnostics);
        (levels, diagnostics)
    }

    fn compute(
        &mut self,
        id: LintScopeId,
        done: &mut Vec<Option<BTreeMap<Key, Spec>>>,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        if done[id.0 as usize].is_some() {
            return;
        }
        let (parent, file) = {
            let scope = self.scopes.get(id);
            (scope.parent, scope.file)
        };
        let mut specs = match parent {
            Some(parent) => {
                self.compute(parent, done, diagnostics);
                done[parent.0 as usize].clone().expect("just computed")
            }
            None => BTreeMap::new(),
        };
        let attrs = self.scopes.get(id).attrs.clone();
        for attr in &attrs {
            for name in &attr.names {
                let keys: Vec<Key> = match name.name {
                    LintName::Warnings => vec![Key::Warnings],
                    other => other.lints().into_iter().map(Key::Lint).collect(),
                };
                // rustc ignores the lints of tools that are not running,
                // expectations too.
                let expects = attr.level == Level::Expect && name.name != LintName::Tool;
                let expectation = expects.then(|| {
                    self.expectations.push(Expectation {
                        file,
                        range: name.range,
                        known: matches!(name.name, LintName::Lint(_)),
                        fulfilled: false,
                    });
                    self.expectations.len() - 1
                });
                for key in keys {
                    let spec = Spec {
                        level: attr.level,
                        name: name.path.clone(),
                        expectation,
                    };
                    insert(&mut specs, key, spec, file, name.range, diagnostics);
                }
            }
        }
        done[id.0 as usize] = Some(specs);
    }

    /// The level of `lint` in `scope`, and the expectation it fulfills.
    fn level(&self, lint: Lint, scope: Option<LintScopeId>) -> (Level, Option<usize>) {
        let specs = scope.map(|scope| &self.specs[scope.0 as usize]);
        let probe = |key| specs.and_then(|specs| specs.get(&key));
        let (mut level, mut expectation) = probe(Key::Lint(lint))
            .map_or((lint.default_level(), None), |spec| {
                (spec.level, spec.expectation)
            });
        // A warning follows `allow`, `expect`, `deny` or `forbid` of the
        // `warnings` group.
        if level == Level::Warn
            && let Some(warnings) = probe(Key::Warnings)
            && warnings.level != Level::Warn
        {
            level = warnings.level;
            expectation = warnings.expectation;
        }
        (level, expectation)
    }

    /// The level of `lint` at `range` in `file`.
    pub fn level_at(&self, lint: Lint, file: FileId, range: TextRange) -> Level {
        let scope = if lint.is_crate_level() {
            self.scopes.crate_scope(file)
        } else {
            self.scopes.scope_at(file, range)
        };
        self.level(lint, scope).0
    }

    /// Applies each lint's level where it is reported (or at its lint
    /// node): drops allowed and expected ones (fulfilling the expectation),
    /// and makes the others warnings or errors.
    pub fn apply(&mut self, diagnostics: Vec<Diagnostic>) -> Vec<Diagnostic> {
        diagnostics
            .into_iter()
            .filter_map(|mut diagnostic| {
                let Some(lint) = diagnostic.lint else {
                    return Some(diagnostic);
                };
                let (file, range) = diagnostic
                    .lint_node
                    .unwrap_or((diagnostic.file, diagnostic.range));
                let scope = if lint.is_crate_level() {
                    self.scopes.crate_scope(file)
                } else {
                    self.scopes.scope_at(file, range)
                };
                let (level, expectation) = self.level(lint, scope);
                match level {
                    Level::Allow => None,
                    Level::Expect => {
                        if let Some(expectation) = expectation {
                            self.expectations[expectation].fulfilled = true;
                        }
                        None
                    }
                    Level::Warn => {
                        diagnostic.severity = Severity::Warning;
                        Some(diagnostic)
                    }
                    Level::Deny | Level::Forbid => {
                        diagnostic.severity = Severity::Error;
                        Some(diagnostic)
                    }
                }
            })
            .collect()
    }

    /// The expectations of lints Bluing implements that nothing fulfilled,
    /// at their levels.
    pub fn unfulfilled_expectations(&mut self) -> Vec<Diagnostic> {
        let unfulfilled = self
            .expectations
            .iter()
            .filter(|expectation| expectation.known && !expectation.fulfilled)
            .map(|expectation| {
                Diagnostic::lint(
                    expectation.file,
                    expectation.range,
                    Lint::UnfulfilledLintExpectations,
                    "this lint expectation is unfulfilled",
                )
            })
            .collect();
        self.apply(unfulfilled)
    }

    /// An expectation of a lint Bluing does not implement may be
    /// unfulfilled, which is an error where that is denied.
    fn unsupported_expectations(&self, diagnostics: &mut Vec<Diagnostic>) {
        for expectation in &self.expectations {
            if expectation.known {
                continue;
            }
            let scope = self.scopes.scope_at(expectation.file, expectation.range);
            let (level, _) = self.level(Lint::UnfulfilledLintExpectations, scope);
            if level >= Level::Deny {
                let message = "this lint expectation is not supported yet where unfulfilled \
                               expectations are denied: Bluing does not check the lint";
                diagnostics.push(Diagnostic::new(
                    expectation.file,
                    expectation.range,
                    Code::NotYetSupported,
                    message,
                ));
            }
        }
    }
}

/// Sets `key`'s level in `specs`, as rustc's `insert_spec` does.
fn insert(
    specs: &mut BTreeMap<Key, Spec>,
    key: Key,
    spec: Spec,
    file: FileId,
    range: TextRange,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let old = specs.get(&key).map(|old| old.level);
    if old == Some(Level::Forbid) {
        match spec.level {
            Level::Forbid => {}
            // A `deny` inside a `forbid` changes nothing.
            Level::Deny => return,
            _ => {
                let message = format!(
                    "{}({}) incompatible with previous forbid",
                    spec.level.as_str(),
                    spec.name
                );
                diagnostics.push(Diagnostic::new(file, range, Code::Attribute, message));
                return;
            }
        }
    }
    // `expect(unfulfilled_lint_expectations)` would suppress itself.
    if spec.level == Level::Expect && key == Key::Lint(Lint::UnfulfilledLintExpectations) {
        return;
    }
    specs.insert(key, spec);
}
