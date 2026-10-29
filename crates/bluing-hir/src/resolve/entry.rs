//! The entry function of an executable: rustc's `resolve_main` (the
//! resolver's `main_def`: `main` in the crate root's value namespace,
//! an imported one too) and `entry_fn` (`rustc_passes/src/entry.rs`),
//! which reports a crate without one (E0601). Its type is checked with
//! the crate's items (`bluing_typeck::entry`).

use bluing_base::{Code, Diagnostic, TextRange, TextSize};

use super::{Lookup, NameEnv, Namespace, Res, Resolutions};
use crate::{CrateGraph, DefId, Files, Hir, Name};

/// Finds the `main` of each executable in `graph`, recording it in
/// `resolutions.entry_fns`; the diagnostics of those without one.
pub(crate) fn find_entry_fns(
    hir: &Hir,
    graph: &CrateGraph,
    files: &Files,
    resolutions: &mut Resolutions,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let mut found = Vec::new();
    {
        let env = NameEnv::finished(hir, graph, resolutions);
        for (krate, data) in graph.crates() {
            if !data.is_executable() {
                continue;
            }
            let root = resolutions.crate_roots[krate];
            let main = match env.lookup_in_module(root, &Name::new("main"), Namespace::Values, true)
            {
                Lookup::Found(binding) => Some(binding.def.res()),
                Lookup::Ambiguous | Lookup::NotFound | Lookup::Undetermined => None,
            };
            match main {
                Some(Res::Def(DefId::Fn(id))) => found.push((krate, id)),
                // rustc points at the end of the crate's root file.
                _ => {
                    let file = hir.modules[root].file;
                    let end = TextSize::of(files.get(file).text.as_str());
                    let message = format!("`main` function not found in crate `{}`", data.name);
                    diagnostics.push(Diagnostic::new(
                        file,
                        TextRange::empty(end),
                        Code::NoMain,
                        message,
                    ));
                }
            }
        }
    }
    for (krate, id) in found {
        resolutions.entry_fns.insert(krate, id);
    }
    diagnostics
}
