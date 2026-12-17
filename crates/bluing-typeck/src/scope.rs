//! The traits whose methods a body can call: those its module can name
//! (defined, imported, glob-imported, `use Trait as _`, or from the
//! prelude), as rustc requires for method calls and type-relative paths.

use bluing_hir::resolve::{Namespace, ScopeDef};
use bluing_hir::{DefId, ModuleId, TraitId};
use bluing_ty::TyCx;

pub fn traits_in_scope(cx: &TyCx<'_>, module: ModuleId) -> Vec<TraitId> {
    let mut traits = Vec::new();
    let mut add = |def: ScopeDef| {
        if let ScopeDef::Def(DefId::Trait(id)) = def
            && !traits.contains(&id)
        {
            traits.push(id);
        }
    };
    let mut scopes = vec![module];
    let krate = cx.hir.modules[module].krate;
    if let Some(&prelude) = cx.resolutions.preludes.get(krate) {
        scopes.push(prelude);
    }
    for scope_module in scopes {
        let Some(scope) = cx.resolutions.scopes.get(scope_module) else {
            continue;
        };
        for (_, bindings) in scope.iter(Namespace::Types) {
            match bindings.explicit {
                Some(binding) => add(binding.def),
                None => {
                    for binding in &bindings.globs {
                        add(binding.def);
                    }
                }
            }
        }
        for binding in &scope.unnamed_traits {
            add(binding.def);
        }
    }
    traits
}
