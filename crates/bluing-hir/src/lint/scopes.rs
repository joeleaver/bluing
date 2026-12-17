//! Lint scopes: the nodes with lint level attributes, nested as rustc's
//! HIR nests them. Attributes only go on a node's own syntax, so the scope
//! deciding a lint's level at some source is the innermost one whose node
//! contains it, then that node's ancestors; a module file is inside its
//! `mod` declaration, and a derive's impl beside the item it derives for.

use std::collections::HashMap;

use bluing_base::{FileId, TextRange};
use bluing_syntax::ra_ap_syntax::{AstNode, SyntaxKind, SyntaxNode, ast};
use bluing_syntax::{LintAttr, lint_attr};

use crate::Files;
use crate::hir::{Hir, Loc};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LintScopeId(pub u32);

impl LintScopeId {
    fn index(self) -> usize {
        self.0 as usize
    }
}

/// A node with lint level attributes.
#[derive(Debug)]
pub struct LintScope {
    pub file: FileId,
    /// The node, with its outer attributes.
    pub range: TextRange,
    /// Its depth in the file's syntax tree, to order nodes of equal range.
    depth: u32,
    /// The scope around it.
    pub parent: Option<LintScopeId>,
    /// Its outer and inner lint level attributes, in order.
    pub attrs: Vec<LintAttr>,
}

#[derive(Debug, Default)]
pub struct LintScopes {
    pub scopes: Vec<LintScope>,
    by_file: HashMap<FileId, Vec<LintScopeId>>,
    /// The scope around each file's top level.
    file_parents: HashMap<FileId, Option<LintScopeId>>,
    /// The crate root's scope of each file's crate, if it has attributes.
    crate_scopes: HashMap<FileId, Option<LintScopeId>>,
}

impl LintScopes {
    /// The lint scopes of every file in `files`.
    pub(crate) fn build(hir: &Hir, files: &Files) -> LintScopes {
        let mut scopes = LintScopes::default();
        // Each scope's parent within its file; `None` where the file's
        // parent applies.
        let mut parents_in_file = Vec::new();
        for (file, data) in files.iter() {
            scopes.collect_file(file, data.tree.syntax(), &mut parents_in_file);
        }
        // Files: a module file is inside its `mod` declaration, a derive's
        // expansion beside the item, a crate root inside nothing.
        let mut file_parents = HashMap::new();
        for (_, module) in hir.modules.iter() {
            if let (Some(decl), Some(parent)) = (module.decl, module.parent)
                && module.file != hir.modules[parent].file
            {
                file_parents.insert(module.file, scopes.scope_at(decl.file, decl.range));
            }
        }
        for (file, data) in files.iter() {
            if let Some(origin) = &data.origin {
                file_parents.insert(file, scopes.scope_beside(files, origin.item));
            }
        }
        scopes.file_parents = file_parents;
        // The crate's own attributes are its root file's inner ones.
        for (id, module) in hir.modules.iter() {
            let root = hir.modules[hir.crate_root(id)].file;
            let scope = scopes.by_file.get(&root).and_then(|ids| {
                ids.iter()
                    .copied()
                    .find(|&scope| scopes.scopes[scope.index()].depth == 1)
            });
            scopes.crate_scopes.insert(module.file, scope);
        }
        for (file, data) in files.iter() {
            if let Some(origin) = &data.origin {
                let scope = scopes
                    .crate_scopes
                    .get(&origin.item.file)
                    .copied()
                    .flatten();
                scopes.crate_scopes.insert(file, scope);
            }
        }
        for (index, parent) in parents_in_file.into_iter().enumerate() {
            let file = scopes.scopes[index].file;
            scopes.scopes[index].parent =
                parent.or_else(|| scopes.file_parents.get(&file).copied().flatten());
        }
        scopes
    }

    fn collect_file(
        &mut self,
        file: FileId,
        root: &SyntaxNode,
        parents: &mut Vec<Option<LintScopeId>>,
    ) {
        // The scope of each node with lint attributes, by node.
        let mut of_node: HashMap<SyntaxNode, LintScopeId> = HashMap::new();
        for attr in root.descendants().filter_map(ast::Attr::cast) {
            let Some(lint_attr) = lint_attr(&attr) else {
                continue;
            };
            let Some(node) = scope_node(&attr) else {
                continue;
            };
            let id = match of_node.get(&node) {
                Some(&id) => id,
                None => {
                    let id = LintScopeId(u32::try_from(self.scopes.len()).expect("few scopes"));
                    let depth = u32::try_from(node.ancestors().count()).expect("a shallow tree");
                    self.scopes.push(LintScope {
                        file,
                        range: node.text_range(),
                        depth,
                        parent: None,
                        attrs: Vec::new(),
                    });
                    // The nearest ancestor with a scope comes first in a
                    // preorder walk, so it is known already.
                    let parent = node
                        .ancestors()
                        .skip(1)
                        .find_map(|ancestor| of_node.get(&ancestor).copied());
                    parents.push(parent);
                    of_node.insert(node, id);
                    self.by_file.entry(file).or_default().push(id);
                    id
                }
            };
            self.scopes[id.index()].attrs.push(lint_attr);
        }
    }

    /// The innermost scope around `range` in `file`, or else around the
    /// file.
    pub fn scope_at(&self, file: FileId, range: TextRange) -> Option<LintScopeId> {
        self.innermost(file, |scope| scope.range.contains_range(range))
            .or_else(|| self.file_parents.get(&file).copied().flatten())
    }

    /// The scope of the crate `file` is in: where lints reported for the
    /// whole crate take their levels.
    pub fn crate_scope(&self, file: FileId) -> Option<LintScopeId> {
        self.crate_scopes.get(&file).copied().flatten()
    }

    /// The innermost scope around the item at `item` but not the item's
    /// own: where an impl beside it would be.
    fn scope_beside(&self, files: &Files, item: Loc) -> Option<LintScopeId> {
        let root = files.get(item.file).tree.syntax().clone();
        let node = root
            .covering_element(item.range)
            .ancestors()
            .find(|node| ast::Item::can_cast(node.kind()))
            .map_or(item.range, |node| node.text_range());
        self.innermost(item.file, |scope| {
            scope.range.contains_range(node) && scope.range != node
        })
        .or_else(|| self.file_parents.get(&item.file).copied().flatten())
    }

    fn innermost(&self, file: FileId, around: impl Fn(&LintScope) -> bool) -> Option<LintScopeId> {
        self.by_file
            .get(&file)?
            .iter()
            .copied()
            .filter(|&id| around(&self.scopes[id.index()]))
            .max_by_key(|&id| {
                let scope = &self.scopes[id.index()];
                (
                    scope.range.start(),
                    std::cmp::Reverse(scope.range.end()),
                    scope.depth,
                )
            })
    }

    pub fn get(&self, id: LintScopeId) -> &LintScope {
        &self.scopes[id.index()]
    }
}

/// The node a lint level attribute applies to: an outer attribute's node,
/// or the module, impl, trait or function whose body holds an inner one.
fn scope_node(attr: &ast::Attr) -> Option<SyntaxNode> {
    let parent = attr.syntax().parent()?;
    if attr.kind() == ast::AttrKind::Outer {
        return Some(parent);
    }
    match parent.kind() {
        SyntaxKind::SOURCE_FILE => Some(parent),
        SyntaxKind::ITEM_LIST | SyntaxKind::ASSOC_ITEM_LIST => parent.parent(),
        SyntaxKind::STMT_LIST => parent.parent()?.parent(),
        _ => None,
    }
}
