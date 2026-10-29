//! The type of an executable's `main`, as rustc's `check_main_fn_ty`
//! (`rustc_hir_analysis/src/check/entry.rs`) checks it, in its order:
//! not `async` (E0752); a return type that implements `Termination`
//! (E0277); the signature `fn() -> T`, safe and of the Rust ABI (E0580);
//! no generic parameters (E0131), then no `where` clause (E0646).
//! `#[track_caller]` and `#[target_feature]`, which rustc also rejects
//! there, are attributes Bluing does not allow anywhere. A return type
//! with late-bound regions cannot happen: `main` has no parameters to
//! bind them.

use bluing_base::{Code, Diagnostic};
use bluing_hir::body::BodyOwner;
use bluing_hir::{CrateId, FnId};
use bluing_ty::predicates::Predicate;
use bluing_ty::ty::{Abi, GenericArg};
use bluing_ty::{ConstEval, TraitRef, TyCx};

use crate::body_env::BodyEnv;

/// Checks the `main` of each executable among `crates`.
pub(crate) fn check(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, crates: &[CrateId]) {
    for &krate in crates {
        if let Some(&main) = cx.resolutions.entry_fns.get(krate) {
            check_main_fn_ty(cx, consts, main);
        }
    }
}

fn check_main_fn_ty(cx: &mut TyCx<'_>, consts: &mut dyn ConstEval, main: FnId) {
    let function = &cx.hir.functions[main];
    let (file, range) = (function.loc.file, function.loc.range);
    let error = |cx: &mut TyCx<'_>, code: Code, message: String| {
        cx.diagnostics
            .push(Diagnostic::new(file, range, code, message));
    };
    if function.is_async {
        let message = "`main` function is not allowed to be `async`".to_owned();
        return error(cx, Code::MainSignature, message);
    }
    let sig = cx.items.fn_sigs[main];
    let tys = cx.interner.tys(sig.inputs_and_output).to_vec();
    let (&output, inputs) = tys.split_last().expect("a signature has a return type");
    if let Some(termination) = cx.lang_trait("termination") {
        let mut env = BodyEnv::new(cx, BodyOwner::Fn(main));
        let substs = cx.interner.substs(vec![GenericArg::Ty(output)]);
        let predicate = Predicate::Trait(TraitRef {
            trait_id: termination,
            substs,
        });
        match env.holds_unless_std_pending(cx, consts, predicate) {
            Some(true) => {}
            Some(false) => {
                let message = format!(
                    "`main` has invalid return type `{}`",
                    cx.display(output, None)
                );
                return error(cx, Code::TraitBound, message);
            }
            None => {
                let message = format!(
                    "`main` returning `{}` is not supported yet",
                    cx.display(output, None)
                );
                return error(cx, Code::NotYetSupported, message);
            }
        }
    }
    if !inputs.is_empty() || sig.is_unsafe || sig.abi != Abi::Rust {
        let message = "`main` function has wrong type".to_owned();
        return error(cx, Code::MainSignature, message);
    }
    let generics = &cx.hir.functions[main].generics;
    if let Some(param) = generics.params.first() {
        let message = "`main` function is not allowed to have generic parameters".to_owned();
        cx.diagnostics.push(Diagnostic::new(
            file,
            param.range,
            Code::MainSignature,
            message,
        ));
    } else if !generics.where_predicates.is_empty() {
        let message = "`main` function is not allowed to have a `where` clause".to_owned();
        error(cx, Code::MainSignature, message);
    }
}
