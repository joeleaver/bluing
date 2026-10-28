//! What is computed of each body when it is first needed, as rustc's
//! queries compute it: its type checking results, its built MIR, its
//! qualifs, and constant evaluation, which needs the others. Type checking
//! asks for constants' values to normalize the types they are in, so
//! evaluating one may type check and build the bodies it runs.

use std::rc::Rc;

use rustc_hash::FxHashMap;

use bluing_base::{Code, Diagnostic};
use bluing_hir::body::BodyOwner;
use bluing_hir::lint::LintLevels;
use bluing_hir::{AnonConstId, CrateId};
use bluing_ty::ty::Const;
use bluing_ty::{ConstEval, TyCx};
use bluing_typeck::{BodyEnv, TypeckResults};

use crate::check_consts::{QualifState, owner_loc, owner_name};
use crate::interpret::{EvalState, Evaluator};
use crate::mir::Body;
use crate::pattern_analysis::PatCx;
use crate::thir::ThirBody;
use crate::thir::check_match::check_match;

/// How far computing something got.
enum Progress<T> {
    InProgress,
    Done(T),
}

/// Why a body has no MIR.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoMir {
    /// The body is another crate's.
    OtherCrate,
    /// Type checking it found errors, or needed the body itself (a cycle):
    /// both reported.
    Erroneous,
}

/// Everything computed per body, and what constant evaluation keeps.
pub struct Queries {
    pub lints: LintLevels,
    /// The crates whose bodies are checked; other crates' (the standard
    /// library's) are trusted, as rustc trusts its precompiled one.
    crates: Vec<CrateId>,
    /// Whether other crates' bodies are built too, for code generation,
    /// which compiles the standard library with the script (rustc links
    /// its own precompiled).
    build_other_crates: bool,
    typeck: FxHashMap<BodyOwner, Progress<Option<Rc<TypeckResults>>>>,
    thir: FxHashMap<BodyOwner, Progress<Result<Rc<ThirBody>, NoMir>>>,
    matches_checked: FxHashMap<BodyOwner, Progress<Result<(), NoMir>>>,
    built: FxHashMap<BodyOwner, Progress<Result<Rc<Body>, NoMir>>>,
    pub(crate) qualifs: QualifState,
    pub eval: EvalState,
    /// What constant evaluation and const checking reported.
    pub diagnostics: Vec<Diagnostic>,
}

impl Queries {
    pub fn new(lints: LintLevels, crates: &[CrateId]) -> Self {
        Queries {
            lints,
            crates: crates.to_vec(),
            build_other_crates: false,
            typeck: FxHashMap::default(),
            thir: FxHashMap::default(),
            matches_checked: FxHashMap::default(),
            built: FxHashMap::default(),
            qualifs: QualifState::default(),
            eval: EvalState::default(),
            diagnostics: Vec::new(),
        }
    }

    /// `owner`'s type checking results, checked once; `None` for another
    /// crate's body, or one whose type checking needs itself (a cycle,
    /// reported).
    pub fn typeck(&mut self, cx: &mut TyCx<'_>, owner: BodyOwner) -> Option<Rc<TypeckResults>> {
        match self.typeck.get(&owner) {
            Some(Progress::Done(results)) => return results.clone(),
            Some(Progress::InProgress) => {
                self.cycle(cx, owner, "type-checking");
                return None;
            }
            None => {}
        }
        if !self.builds(cx, owner) {
            return None;
        }
        let bodies = cx.bodies;
        self.typeck.insert(owner, Progress::InProgress);
        let errors_before = self.error_count();
        let mut results = bluing_typeck::check_body(cx, self, &bodies[&owner]);
        // Errors evaluating the constants its types need (a cycle through
        // the body itself among them) taint it too, as rustc's
        // `tainted_by_errors` counts every error reported while checking.
        results.tainted_by_errors |= self.error_count() > errors_before;
        let results = Some(Rc::new(results));
        self.typeck.insert(owner, Progress::Done(results.clone()));
        results
    }

    /// `owner`'s MIR, built once from a body that type checked without
    /// errors, validated and simplified (rustc's `mir_built`).
    pub fn mir_built(&mut self, cx: &mut TyCx<'_>, owner: BodyOwner) -> Result<Rc<Body>, NoMir> {
        match self.built.get(&owner) {
            Some(Progress::Done(built)) => return built.clone(),
            Some(Progress::InProgress) => {
                self.cycle(cx, owner, "building MIR for");
                return Err(NoMir::Erroneous);
            }
            None => {}
        }
        let built = self.build(cx, owner);
        self.built.insert(owner, Progress::Done(built.clone()));
        built
    }

    fn build(&mut self, cx: &mut TyCx<'_>, owner: BodyOwner) -> Result<Rc<Body>, NoMir> {
        self.check_match(cx, owner)?;
        let thir = self.thir_body(cx, owner)?;
        self.built.insert(owner, Progress::InProgress);
        let body = &cx.bodies[&owner];
        let mut env = BodyEnv::new(cx, owner);
        let ThirBody { thir, root, scopes } = &*thir;
        let mut mir = crate::build_mir(cx, self, &mut env, body, thir, *root, scopes);
        crate::mir::assert_valid(cx, self, &mut env, owner, &mir);
        crate::transform::simplify_cfg(&mut mir);
        Ok(Rc::new(mir))
    }

    /// `owner`'s THIR, built once from a body that type checked without
    /// errors (rustc's `thir_body`).
    pub fn thir_body(
        &mut self,
        cx: &mut TyCx<'_>,
        owner: BodyOwner,
    ) -> Result<Rc<ThirBody>, NoMir> {
        match self.thir.get(&owner) {
            Some(Progress::Done(thir)) => return thir.clone(),
            Some(Progress::InProgress) => {
                self.cycle(cx, owner, "building THIR for");
                return Err(NoMir::Erroneous);
            }
            None => {}
        }
        let thir = self.build_thir(cx, owner);
        self.thir.insert(owner, Progress::Done(thir.clone()));
        thir
    }

    fn build_thir(&mut self, cx: &mut TyCx<'_>, owner: BodyOwner) -> Result<Rc<ThirBody>, NoMir> {
        if !self.builds(cx, owner) {
            return Err(NoMir::OtherCrate);
        }
        let results = self.typeck(cx, owner).ok_or(NoMir::Erroneous)?;
        if results.tainted_by_errors {
            return Err(NoMir::Erroneous);
        }
        self.thir.insert(owner, Progress::InProgress);
        let scopes = crate::scope::scope_tree(&cx.bodies[&owner]);
        let (thir, root) = crate::thir::build_thir(cx, self, owner, &results, &scopes);
        Ok(Rc::new(ThirBody { thir, root, scopes }))
    }

    /// Checks `owner`'s matches and patterns once, on its THIR (rustc's
    /// `check_match`); an error means MIR is not built.
    pub fn check_match(&mut self, cx: &mut TyCx<'_>, owner: BodyOwner) -> Result<(), NoMir> {
        match self.matches_checked.get(&owner) {
            Some(Progress::Done(checked)) => return *checked,
            Some(Progress::InProgress) => {
                self.cycle(cx, owner, "match-checking");
                return Err(NoMir::Erroneous);
            }
            None => {}
        }
        let thir = self.thir_body(cx, owner);
        self.matches_checked.insert(owner, Progress::InProgress);
        let checked = thir.and_then(|thir| {
            let body = &cx.bodies[&owner];
            let mut env = BodyEnv::new(cx, owner);
            let mut diagnostics = Vec::new();
            let mut pcx = PatCx {
                cx,
                consts: self,
                env: &mut env,
            };
            let ok = check_match(&mut pcx, body, &thir.thir, thir.root, &mut diagnostics);
            self.diagnostics.extend(diagnostics);
            if ok { Ok(()) } else { Err(NoMir::Erroneous) }
        });
        self.matches_checked.insert(owner, Progress::Done(checked));
        checked
    }

    /// Whether `owner` is a body of a crate being checked.
    pub fn is_checked(&self, cx: &TyCx<'_>, owner: BodyOwner) -> bool {
        self.crates.contains(&bluing_typeck::body_crate(cx, owner))
    }

    /// From now on, builds other crates' bodies too when they are needed,
    /// trusted: code generation compiles them.
    pub fn build_other_crates(&mut self) {
        self.build_other_crates = true;
        // What was refused as another crate's is built when asked again.
        self.thir
            .retain(|_, thir| !matches!(thir, Progress::Done(Err(NoMir::OtherCrate))));
        (self.matches_checked)
            .retain(|_, checked| !matches!(checked, Progress::Done(Err(NoMir::OtherCrate))));
        self.built
            .retain(|_, built| !matches!(built, Progress::Done(Err(NoMir::OtherCrate))));
    }

    fn builds(&self, cx: &TyCx<'_>, owner: BodyOwner) -> bool {
        self.build_other_crates || self.is_checked(cx, owner)
    }

    /// How many errors (but lints) constant evaluation and const checking
    /// reported (rustc's `err_count_excluding_lint_errs`).
    fn error_count(&self) -> usize {
        (self.diagnostics.iter())
            .filter(|d| d.is_error() && d.lint.is_none())
            .count()
    }

    /// Reports that `owner`'s `what` needs itself (E0391).
    fn cycle(&mut self, cx: &TyCx<'_>, owner: BodyOwner, what: &str) {
        let (file, range) = owner_loc(cx, owner);
        let name = owner_name(cx, owner);
        let cycle = Diagnostic::new(
            file,
            range,
            Code::Cycle,
            format!("cycle detected when {what} `{name}`"),
        );
        if !self.diagnostics.contains(&cycle) {
            self.diagnostics.push(cycle);
        }
    }
}

impl ConstEval for Queries {
    fn eval_anon_const(&mut self, cx: &mut TyCx<'_>, id: AnonConstId) -> Const {
        let env = BodyEnv::new(cx, BodyOwner::AnonConst(id));
        Evaluator::with_env(cx, self, env).eval_anon_const(id)
    }
}
