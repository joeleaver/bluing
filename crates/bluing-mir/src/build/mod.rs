//! Building MIR from THIR, as rustc's `rustc_mir_build::builder` builds it:
//! expressions as places, operands or rvalues or into a destination
//! (`expr/`), blocks and statements (`block.rs`), `match` as a decision tree
//! (`matches/`), and the scopes that drop values and end their storage on
//! every way out of them (`scope.rs`).
//!
//! The shape of the result matters beyond what the code does: borrow
//! checking (milestone 5) must agree with NLL, which works on this MIR.

mod block;
mod cfg;
mod expr;
mod matches;
mod scope;

use bluing_base::TextRange;
use std::collections::HashMap;

use bluing_hir::body::{Body as HirBody, BodyOwner, LocalId};
use bluing_hir::hir::SelfParamKind;
use bluing_ty::ty::{Mutability, Ty};
use bluing_ty::{ConstEval, TyCx};
use bluing_typeck::{BindingMode, BodyEnv};

use crate::mir::{
    BasicBlock, BindingForm, Body, ImplicitSelfKind, Local, LocalDecl, LocalInfo,
    OUTERMOST_SOURCE_SCOPE, Place, RETURN_PLACE, START_BLOCK, SourceInfo, SourceScope,
    SourceScopeData, TerminatorKind, VarDebugInfo,
};
use crate::scope::{Scope, ScopeData, ScopeNode, ScopeTree};
use crate::thir::{ExprId, LintLevel, PatKind, Thir};
use cfg::Cfg;
use scope::{DropKind, Scopes};

/// Builds the MIR of `body` from its THIR (`root` is the root
/// expression), with the region scopes it was built with.
pub fn build_mir(
    cx: &mut TyCx<'_>,
    consts: &mut dyn ConstEval,
    env: &mut BodyEnv,
    body: &HirBody,
    thir: &Thir,
    root: ExprId,
    scopes: &ScopeTree,
) -> Body {
    let return_ty = thir.exprs[root].ty;
    let mut builder = Builder::new(cx, consts, env, body, thir, scopes, return_ty);
    match body.owner {
        BodyOwner::Fn(_) => builder.construct_fn(root),
        BodyOwner::Const(_) | BodyOwner::Static(_) | BodyOwner::AnonConst(_) => {
            builder.construct_const(root)
        }
    }
    builder.remove_uninhabited_returns();
    builder.finish()
}

/// A block and something computed on the way to it: the block where
/// building continues.
#[must_use = "the block is where building continues"]
struct BlockAnd<T>(BasicBlock, T);

impl BlockAnd<()> {
    fn into_block(self) -> BasicBlock {
        self.0
    }
}

trait BlockAndExt {
    fn and<T>(self, value: T) -> BlockAnd<T>;
    fn unit(self) -> BlockAnd<()>;
}

impl BlockAndExt for BasicBlock {
    fn and<T>(self, value: T) -> BlockAnd<T> {
        BlockAnd(self, value)
    }

    fn unit(self) -> BlockAnd<()> {
        BlockAnd(self, ())
    }
}

/// `let x = unpack!(block = self.f(block, ..));`: continues at the block
/// `f` returns and takes its value.
macro_rules! unpack {
    ($block:ident = $call:expr) => {{
        let $crate::build::BlockAnd(next, value) = $call;
        $block = next;
        value
    }};
}
use unpack;

/// The locals of a binding: one, or in an arm with a guard also the
/// reference the guard reads it through.
#[derive(Clone, Copy, Debug)]
enum LocalsForNode {
    One(Local),
    ForGuard {
        ref_for_guard: Local,
        for_arm_body: Local,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ForGuard {
    RefWithinGuard,
    OutsideGuard,
}

impl LocalsForNode {
    fn local_id(self, for_guard: ForGuard) -> Local {
        match (self, for_guard) {
            (LocalsForNode::One(local), ForGuard::OutsideGuard)
            | (
                LocalsForNode::ForGuard {
                    ref_for_guard: local,
                    ..
                },
                ForGuard::RefWithinGuard,
            )
            | (
                LocalsForNode::ForGuard {
                    for_arm_body: local,
                    ..
                },
                ForGuard::OutsideGuard,
            ) => local,
            (LocalsForNode::One(_), ForGuard::RefWithinGuard) => {
                unreachable!("a binding outside a guard has no reference for it")
            }
        }
    }
}

/// The bindings of the match arm whose guard is being built: in it they
/// are read through references.
struct GuardFrame {
    locals: Vec<LocalId>,
}

struct Builder<'a, 'cx> {
    cx: &'a mut TyCx<'cx>,
    consts: &'a mut dyn ConstEval,
    env: &'a mut BodyEnv,
    hir: &'a HirBody,
    thir: &'a Thir,
    region_scope_tree: &'a ScopeTree,
    cfg: Cfg,
    scopes: Scopes,
    source_scopes: Vec<SourceScopeData>,
    /// The source scope statements and terminators are built in.
    source_scope: SourceScope,
    local_decls: Vec<LocalDecl>,
    arg_count: usize,
    var_indices: HashMap<LocalId, LocalsForNode>,
    var_debug_info: Vec<VarDebugInfo>,
    /// The bindings of the guards being built, innermost last.
    guard_context: Vec<GuardFrame>,
    /// Temporaries of a guard built once per alternative of an
    /// or-pattern, made once: in `fixed_temps_scope`, the guard's scope.
    fixed_temps: HashMap<ExprId, Local>,
    fixed_temps_scope: Option<Scope>,
    /// The `()` a loop body's value goes to.
    unit_temp: Option<Place>,
}

impl<'a, 'cx> Builder<'a, 'cx> {
    fn new(
        cx: &'a mut TyCx<'cx>,
        consts: &'a mut dyn ConstEval,
        env: &'a mut BodyEnv,
        hir: &'a HirBody,
        thir: &'a Thir,
        region_scope_tree: &'a ScopeTree,
        return_ty: Ty,
    ) -> Self {
        let mut builder = Builder {
            cx,
            consts,
            env,
            hir,
            thir,
            region_scope_tree,
            cfg: Cfg::default(),
            scopes: Scopes::default(),
            source_scopes: Vec::new(),
            source_scope: OUTERMOST_SOURCE_SCOPE,
            local_decls: Vec::new(),
            arg_count: thir.params.len(),
            var_indices: HashMap::new(),
            var_debug_info: Vec::new(),
            guard_context: Vec::new(),
            fixed_temps: HashMap::new(),
            fixed_temps_scope: None,
            unit_temp: None,
        };
        let range = hir.expr_ranges[hir.root];
        builder.push_local(LocalDecl {
            mutability: Mutability::Mut,
            ty: return_ty,
            source_info: SourceInfo::outermost(range),
            info: LocalInfo::Temp,
        });
        assert_eq!(builder.cfg.start_new_block(), START_BLOCK);
        let outermost = builder.new_source_scope(range, LintLevel::Explicit(thir.lint_root));
        assert_eq!(outermost, OUTERMOST_SOURCE_SCOPE);
        builder.source_scopes[outermost.index()].parent = None;
        builder
    }

    fn construct_fn(&mut self, root: ExprId) {
        let call_site = Scope {
            node: ScopeNode::Body,
            data: ScopeData::CallSite,
        };
        let arguments = Scope {
            node: ScopeNode::Body,
            data: ScopeData::Arguments,
        };
        let _: BlockAnd<()> = self.in_scope(call_site, LintLevel::Inherited, |this| {
            let return_block = this
                .in_breakable_scope(None, Place::local(RETURN_PLACE), |this| {
                    Some(this.in_scope(arguments, LintLevel::Inherited, |this| {
                        this.args_and_body(START_BLOCK, arguments, root)
                    }))
                })
                .into_block();
            let range = this.thir.exprs[root].range;
            let source_info = this.source_info(range);
            this.cfg
                .terminate(return_block, source_info, TerminatorKind::Return);
            this.build_drop_trees();
            return_block.unit()
        });
    }

    fn construct_const(&mut self, root: ExprId) {
        let block = self
            .expr_into_dest(Place::local(RETURN_PLACE), START_BLOCK, root)
            .into_block();
        let range = self.thir.exprs[root].range;
        self.cfg
            .terminate(block, self.source_info(range), TerminatorKind::Return);
        self.build_drop_trees();
    }

    /// Declares the arguments, binds their patterns, and builds the body
    /// into the return place.
    fn args_and_body(
        &mut self,
        mut block: BasicBlock,
        argument_scope: Scope,
        root: ExprId,
    ) -> BlockAnd<()> {
        let thir = self.thir;
        let body_range = self.hir.expr_ranges[self.hir.root];
        for param in &thir.params {
            let range = match (&param.pat, param.self_local) {
                (Some(pat), _) => pat.range,
                (None, Some(var)) => self.hir.locals[var].range,
                (None, None) => body_range,
            };
            let source_info = SourceInfo::outermost(range);
            let local = self.push_local(LocalDecl {
                mutability: Mutability::Mut,
                ty: param.ty,
                source_info,
                info: LocalInfo::Temp,
            });
            // A parameter that is just a name has it for debugging.
            if let Some(var) = simple_binding(param) {
                self.var_debug_info.push(VarDebugInfo {
                    name: self.hir.locals[var].name.clone(),
                    source_info,
                    local,
                });
            }
        }
        // The source scope where the variables of parameter patterns are
        // visible, shared by all of them.
        let mut scope = None;
        for (index, param) in thir.params.iter().enumerate() {
            let local = Local(index as u32 + 1);
            let place = Place::local(local);
            // Drop (the parts of) the argument the pattern does not move.
            self.schedule_drop(argument_scope, local, DropKind::Value);
            let original_source_scope = self.source_scope;
            let range = self.local_decls[local.index()].source_info.range;
            if let LintLevel::Explicit(root) = param.lint_level {
                let parent = self.current_lint_root();
                self.maybe_new_source_scope(range, root, parent);
            }
            if let Some(var) = param.self_local {
                let mutable = self.hir.locals[var].mutable;
                let form = self.self_binding_form(mutable, range);
                self.bind_simple_argument(local, var, mutable, form);
            } else {
                let pat = param.pat.as_ref().expect("a parameter has a pattern");
                match &pat.kind {
                    // A simple binding is the argument itself.
                    PatKind::Binding {
                        local: var,
                        mode: BindingMode::Move,
                        mutable,
                        subpattern: None,
                        ..
                    } => self.bind_simple_argument(
                        local,
                        *var,
                        *mutable,
                        BindingForm::Var {
                            opt_match_place: Some((None, pat.range)),
                        },
                    ),
                    _ => {
                        scope = self.declare_bindings(
                            scope,
                            body_range,
                            pat,
                            None,
                            Some((Some(&place), pat.range)),
                            true,
                        );
                        block = (self.place_into_pattern(block, pat, place, false)).into_block();
                    }
                }
            }
            self.source_scope = original_source_scope;
        }
        if let Some(source_scope) = scope {
            self.source_scope = source_scope;
        }
        self.expr_into_dest(Place::local(RETURN_PLACE), block, root)
    }

    /// How `self` is bound: written without a type, it is rustc's implicit
    /// `self`; with one (`self: Type`), a variable like any parameter's.
    fn self_binding_form(&self, mutable: bool, range: TextRange) -> BindingForm {
        let BodyOwner::Fn(id) = self.hir.owner else {
            unreachable!("only functions have `self`");
        };
        let self_param = self.cx.hir.functions[id].self_param.as_ref();
        match self_param.map(|param| &param.kind) {
            Some(SelfParamKind::Value { .. }) if mutable => {
                BindingForm::ImplicitSelf(ImplicitSelfKind::Mut)
            }
            Some(SelfParamKind::Value { .. }) => BindingForm::ImplicitSelf(ImplicitSelfKind::Imm),
            Some(SelfParamKind::Ref { mutable: false, .. }) => {
                BindingForm::ImplicitSelf(ImplicitSelfKind::RefImm)
            }
            Some(SelfParamKind::Ref { mutable: true, .. }) => {
                BindingForm::ImplicitSelf(ImplicitSelfKind::RefMut)
            }
            Some(SelfParamKind::Typed { .. }) => BindingForm::Var {
                opt_match_place: Some((None, range)),
            },
            None => unreachable!("a `self` local is a `self` parameter's"),
        }
    }

    /// The argument `local` is the variable `var` (in the current source
    /// scope).
    fn bind_simple_argument(
        &mut self,
        local: Local,
        var: LocalId,
        mutable: bool,
        form: BindingForm,
    ) {
        let scope = self.source_scope;
        let decl = &mut self.local_decls[local.index()];
        decl.mutability = if mutable {
            Mutability::Mut
        } else {
            Mutability::Not
        };
        decl.source_info.scope = scope;
        decl.info = LocalInfo::User {
            var,
            mode: BindingMode::Move,
            form,
        };
        self.var_indices.insert(var, LocalsForNode::One(local));
    }

    /// A call whose return type has no values does not return: rustc
    /// removes its return edge so that later analyses (borrow checking)
    /// know, which they could not from `!` alone (an empty enum).
    fn remove_uninhabited_returns(&mut self) {
        for index in 0..self.cfg.basic_blocks.len() {
            let Some(terminator) = &self.cfg.basic_blocks[index].terminator else {
                continue;
            };
            let TerminatorKind::Call {
                destination,
                target: Some(_),
                ..
            } = &terminator.kind
            else {
                continue;
            };
            let ty = destination.ty(&self.local_decls, &mut self.cx.interner).ty;
            if self.env.is_uninhabited(self.cx, self.consts, ty)
                && let Some(terminator) = &mut self.cfg.basic_blocks[index].terminator
                && let TerminatorKind::Call { target, .. } = &mut terminator.kind
            {
                *target = None;
            }
        }
    }

    fn finish(self) -> Body {
        for (index, block) in self.cfg.basic_blocks.iter().enumerate() {
            assert!(
                block.terminator.is_some(),
                "block bb{index} of a built body has no terminator"
            );
        }
        Body {
            owner: crate::mir::MirOwner::Body(self.hir.owner),
            promoted: None,
            basic_blocks: self.cfg.basic_blocks,
            source_scopes: self.source_scopes,
            local_decls: self.local_decls,
            arg_count: self.arg_count,
            var_debug_info: self.var_debug_info,
            // Found once the body is built, before promotion.
            required_consts: Vec::new(),
            phase: crate::mir::MirPhase::Analysis,
        }
    }

    fn push_local(&mut self, decl: LocalDecl) -> Local {
        let local = Local(self.local_decls.len() as u32);
        self.local_decls.push(decl);
        local
    }

    /// A new temporary of type `ty`, which (as rustc's) is in the body's
    /// own source scope.
    fn temp(&mut self, ty: Ty, range: bluing_base::TextRange) -> Place {
        let local = self.push_local(LocalDecl {
            mutability: Mutability::Mut,
            ty,
            source_info: SourceInfo::outermost(range),
            info: LocalInfo::Temp,
        });
        Place::local(local)
    }

    /// The `()` place a loop body's value goes to.
    fn unit_temp(&mut self) -> Place {
        if let Some(place) = &self.unit_temp {
            return place.clone();
        }
        let unit = self.cx.interner.unit();
        let range = self.hir.expr_ranges[self.hir.root];
        let place = self.temp(unit, range);
        self.unit_temp = Some(place.clone());
        place
    }

    fn is_bound_var_in_guard(&self, var: LocalId) -> bool {
        self.guard_context
            .iter()
            .any(|frame| frame.locals.contains(&var))
    }

    fn var_local_id(&self, var: LocalId, for_guard: ForGuard) -> Local {
        self.var_indices[&var].local_id(for_guard)
    }

    fn is_copy(&mut self, ty: Ty) -> bool {
        self.env.is_copy(self.cx, self.consts, ty)
    }

    fn needs_drop(&mut self, ty: Ty) -> bool {
        self.env.needs_drop(self.cx, self.consts, ty)
    }

    fn place_ty(&mut self, place: &Place) -> Ty {
        place.ty(&self.local_decls, &mut self.cx.interner).ty
    }
}

/// The variable a parameter is if its pattern is just a name (`x`, `mut x`
/// or `self`).
fn simple_binding(param: &crate::thir::Param) -> Option<LocalId> {
    match (&param.pat, param.self_local) {
        (None, var) => var,
        (Some(pat), _) => match pat.kind {
            PatKind::Binding {
                local,
                mode: BindingMode::Move,
                subpattern: None,
                ..
            } => Some(local),
            _ => None,
        },
    }
}
