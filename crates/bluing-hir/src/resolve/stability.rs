//! rustc's stability check: code outside the library may not name an item
//! of an unstable feature (E0658), except code a derive wrote whose macro
//! allows that feature (rustc's `allow_internal_unstable`). Bluing's `std`
//! marks such items `#[unstable(feature = "...")]`.

use bluing_base::{Code, Diagnostic, TextRange};

use super::NameEnv;
use crate::{CrateKind, DefId, FileId, ModuleId};

impl NameEnv<'_> {
    /// The error for naming `def` at `range` in `file`, code of `module`,
    /// if `def` is unstable there.
    pub(crate) fn check_stability(
        &self,
        module: ModuleId,
        file: FileId,
        range: TextRange,
        def: DefId,
    ) -> Option<Diagnostic> {
        let feature = self.hir.unstable.get(&def)?;
        if self.graph[self.crate_of(module)].kind == CrateKind::Library {
            return None;
        }
        let allowed = self.hir.internal_unstable.get(&file);
        if allowed.is_some_and(|features| features.contains(feature)) {
            return None;
        }
        let message = format!("use of unstable library feature `{feature}`");
        Some(Diagnostic::new(file, range, Code::Unsupported, message))
    }
}
