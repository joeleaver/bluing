//! Which `mut` variables are used, as rustc's `used_muts.rs` completes the
//! set the visit gathered, and the `unused_mut` lint on the rest.

use std::collections::BTreeSet;

use bluing_base::Diagnostic;
use bluing_base::lint::Lint;

use super::MirBorrowckCtxt;
use crate::mir::{Local, Location, Place, StatementKind, TerminatorKind};

impl MirBorrowckCtxt<'_, '_> {
    /// Adds to the used `mut` variables those never initialized (left to
    /// the unused variable lints) and those moved into a temporary that
    /// was mutated (`temporary_used_locals`), where the temporary is
    /// assigned.
    pub(super) fn gather_used_muts(
        &mut self,
        temporary_used_locals: BTreeSet<Local>,
        mut never_initialized_mut_locals: BTreeSet<Local>,
    ) {
        let body = self.body;
        for (index, block) in body.basic_blocks.iter().enumerate() {
            let block_id = crate::mir::BasicBlock(index as u32);
            for (statement_index, statement) in block.statements.iter().enumerate() {
                if let StatementKind::Assign(into, _) = &statement.kind {
                    never_initialized_mut_locals.remove(&into.local);
                    let location = Location {
                        block: block_id,
                        statement_index,
                    };
                    self.assigned(&temporary_used_locals, into, location);
                }
            }
            if let TerminatorKind::Call { destination, .. } = &block.terminator().kind {
                never_initialized_mut_locals.remove(&destination.local);
                let location = body.terminator_loc(block_id);
                self.assigned(&temporary_used_locals, destination, location);
            }
        }
        self.used_mut.extend(never_initialized_mut_locals);
    }

    /// A temporary that was mutated, assigned at `location`: the `mut` of
    /// the variables moved into it there is used.
    fn assigned(
        &mut self,
        temporary_used_locals: &BTreeSet<Local>,
        into: &Place,
        location: Location,
    ) {
        let Some(local) = into.as_local() else {
            return;
        };
        if !temporary_used_locals.contains(&local) {
            return;
        }
        for &moi in &self.move_data.loc_map[location] {
            let path = self.move_data.moves[moi.index()].path;
            if let Some(user_local) = self.move_data.move_paths[path.index()].place.as_local() {
                self.used_mut.insert(user_local);
            }
        }
    }

    /// The lint on each `mut` variable or argument the code names (without
    /// a leading `_`) whose `mut` is unused.
    pub(super) fn lint_unused_mut(&mut self) {
        let body = self.body;
        for index in 1..body.local_decls.len() {
            let local = Local(index as u32);
            let decl = body.local(local);
            let is_user_or_arg =
                matches!(decl.info, crate::mir::LocalInfo::User { .. }) || index <= body.arg_count;
            if !is_user_or_arg
                || decl.mutability != bluing_ty::ty::Mutability::Mut
                || self.used_mut.contains(&local)
            {
                continue;
            }
            let excluded = self.local_names[index]
                .as_ref()
                .is_none_or(|name| name.to_string().starts_with('_'));
            if excluded {
                continue;
            }
            let diagnostic = Diagnostic::lint(
                self.file,
                decl.source_info.range,
                Lint::UnusedMut,
                "variable does not need to be mutable",
            );
            self.diags.buffer_error(diagnostic);
        }
    }
}
