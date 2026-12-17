//! Checks that a body is well-formed MIR: every block is terminated and
//! jumps to blocks that exist (cleanup blocks only to cleanup blocks),
//! places project into what they can, and every assignment, call, switch
//! and assertion has values of the types it needs. A problem is a bug in
//! MIR building, not in the program.

mod rvalue;

use crate::mir::Spanned;
use bluing_hir::resolve::FieldOwner;
use bluing_ty::ty::{AdtId, Const, FnSig, Ty, TyKind};
use bluing_ty::{ConstEval, TyCx};
use bluing_typeck::BodyEnv;

use super::{
    AssertKind, BasicBlock, Body, Operand, Place, PlaceElem, PlaceTy, SourceScope, StatementKind,
    TerminatorKind, UnwindAction,
};

/// The problems found in `body`, for code in `env`'s body.
pub fn validate(
    body: &Body,
    cx: &mut TyCx<'_>,
    consts: &mut dyn ConstEval,
    env: &mut BodyEnv,
) -> Vec<String> {
    let mut validator = Validator {
        body,
        cx,
        consts,
        env,
        problems: Vec::new(),
        location: String::new(),
    };
    validator.body();
    validator.problems
}

struct Validator<'v, 'cx> {
    body: &'v Body,
    cx: &'v mut TyCx<'cx>,
    consts: &'v mut dyn ConstEval,
    env: &'v mut BodyEnv,
    problems: Vec<String>,
    /// Where the check is, for messages.
    location: String,
}

impl Validator<'_, '_> {
    fn fail(&mut self, message: String) {
        let message = format!("{}: {message}", self.location);
        self.problems.push(message);
    }

    fn body(&mut self) {
        let body = self.body;
        if body.local_decls.len() <= body.arg_count {
            self.location = "body".into();
            self.fail("fewer locals than the return place and arguments".into());
        }
        self.source_scopes();
        for (index, block) in body.basic_blocks.iter().enumerate() {
            for (statement_index, statement) in block.statements.iter().enumerate() {
                self.location = format!("bb{index}[{statement_index}]");
                self.source_scope(statement.source_info.scope);
                self.statement(&statement.kind);
            }
            self.location = format!("bb{index} terminator");
            match &block.terminator {
                Some(terminator) => {
                    self.source_scope(terminator.source_info.scope);
                    self.terminator(&terminator.kind, block.is_cleanup);
                }
                None => self.fail("no terminator".into()),
            }
        }
    }

    /// The source scopes are a tree whose root is the first, and every
    /// local and variable is in one.
    fn source_scopes(&mut self) {
        let body = self.body;
        for (index, scope) in body.source_scopes.iter().enumerate() {
            self.location = format!("scope {index}");
            match scope.parent {
                None if index == 0 => {}
                None => self.fail("a scope other than the first without a parent".into()),
                Some(parent) if parent.index() >= index => {
                    self.fail(format!("parent scope {} made after it", parent.0));
                }
                Some(_) => {}
            }
        }
        if body.source_scopes.is_empty() {
            self.location = "body".into();
            self.fail("no source scope".into());
        }
        for (index, decl) in body.local_decls.iter().enumerate() {
            self.location = format!("_{index}");
            self.source_scope(decl.source_info.scope);
        }
        for info in &body.var_debug_info {
            self.location = format!("debug {}", info.name);
            self.source_scope(info.source_info.scope);
        }
    }

    fn source_scope(&mut self, scope: SourceScope) {
        if scope.index() >= self.body.source_scopes.len() {
            self.fail(format!("scope {} does not exist", scope.0));
        }
    }

    fn statement(&mut self, kind: &StatementKind) {
        match kind {
            StatementKind::Assign(place, rvalue) => {
                let Some(place_ty) = self.place_ty(place) else {
                    return;
                };
                if let Some(rvalue_ty) = self.rvalue_ty(rvalue) {
                    // Before runtime MIR, a value may be of a subtype of
                    // its place's (rustc's `mir_assign_valid_types`).
                    if self.body.phase == crate::mir::MirPhase::Runtime {
                        self.expect_same(place_ty, rvalue_ty, "assignment");
                    } else {
                        self.expect_subtype(place_ty, rvalue_ty, "assignment");
                    }
                }
            }
            StatementKind::FakeRead(_, place) | StatementKind::PlaceMention(place) => {
                self.place_ty(place);
            }
            StatementKind::Nop => {}
            StatementKind::StorageLive(local) | StatementKind::StorageDead(local) => {
                if local.index() <= self.body.arg_count {
                    self.fail(format!("the storage of _{} changes", local.0));
                } else if local.index() >= self.body.local_decls.len() {
                    self.fail(format!("_{} does not exist", local.0));
                }
            }
        }
    }

    fn terminator(&mut self, kind: &TerminatorKind, is_cleanup: bool) {
        let mut normal = Vec::new();
        let mut unwind = None;
        match kind {
            TerminatorKind::Goto { target } => normal.push(*target),
            TerminatorKind::SwitchInt { discr, targets } => {
                if let Some(ty) = self.operand_ty(discr) {
                    let kind = self.cx.interner.kind(ty).clone();
                    if !matches!(
                        kind,
                        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_)
                    ) {
                        self.fail(format!("a switch on {kind:?}"));
                    }
                    if kind == TyKind::Bool && targets.values.iter().any(|(v, _)| *v > 1) {
                        self.fail("a switch on a `bool` with a value besides 0 and 1".into());
                    }
                }
                for (index, (value, block)) in targets.values.iter().enumerate() {
                    if targets.values[..index].iter().any(|(v, _)| v == value) {
                        self.fail(format!("a switch has the value {value} twice"));
                    }
                    normal.push(*block);
                }
                normal.push(targets.otherwise);
            }
            TerminatorKind::UnwindResume => {
                if !is_cleanup {
                    self.fail("`resume` outside a cleanup block".into());
                }
            }
            TerminatorKind::Return | TerminatorKind::Unreachable => {}
            TerminatorKind::Drop {
                place,
                target,
                unwind: action,
                ..
            } => {
                self.place_ty(place);
                normal.push(*target);
                unwind = Some(*action);
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                unwind: action,
                ..
            } => {
                self.call(func, args, destination);
                normal.extend(target);
                unwind = Some(*action);
            }
            TerminatorKind::Assert {
                cond,
                target,
                unwind: action,
                msg,
                ..
            } => {
                if let Some(ty) = self.operand_ty(cond)
                    && !matches!(self.cx.interner.kind(ty), TyKind::Bool)
                {
                    self.fail("an assertion of a value that is not a `bool`".into());
                }
                self.assert_message(msg);
                normal.push(*target);
                unwind = Some(*action);
            }
            TerminatorKind::FalseEdge {
                real_target,
                imaginary_target,
            } => normal.extend([*real_target, *imaginary_target]),
            TerminatorKind::FalseUnwind {
                real_target,
                unwind: action,
            } => {
                normal.push(*real_target);
                unwind = Some(*action);
            }
        }
        for target in normal {
            if let Some(target_is_cleanup) = self.block_is_cleanup(target)
                && target_is_cleanup != is_cleanup
            {
                self.fail(format!(
                    "an edge to bb{} crosses between cleanup and normal blocks",
                    target.0
                ));
            }
        }
        if let Some(UnwindAction::Cleanup(target)) = unwind {
            if is_cleanup {
                self.fail("a cleanup block unwinds to another".into());
            }
            if self.block_is_cleanup(target) == Some(false) {
                self.fail(format!(
                    "the unwind target bb{} is not a cleanup block",
                    target.0
                ));
            }
        }
    }

    fn block_is_cleanup(&mut self, block: BasicBlock) -> Option<bool> {
        match self.body.basic_blocks.get(block.index()) {
            Some(data) => Some(data.is_cleanup),
            None => {
                self.fail(format!("bb{} does not exist", block.0));
                None
            }
        }
    }

    fn call(&mut self, func: &Operand, args: &[Spanned<Operand>], destination: &Place) {
        let Some(func_ty) = self.operand_ty(func) else {
            return;
        };
        let (inputs, output) = match self.cx.interner.kind(func_ty).clone() {
            TyKind::FnDef(callable, substs) => {
                self.env
                    .callable_sig(self.cx, self.consts, callable, substs)
            }
            TyKind::FnPtr(sig) => sig_tys(self.cx, sig),
            other => {
                self.fail(format!("a call of {other:?}"));
                return;
            }
        };
        if inputs.len() != args.len() {
            self.fail(format!(
                "a call with {} arguments of a function taking {}",
                args.len(),
                inputs.len()
            ));
            return;
        }
        for (arg, input) in args.iter().zip(inputs) {
            if let Some(ty) = self.operand_ty(&arg.node) {
                self.expect_subtype(input, ty, "argument");
            }
        }
        if let Some(ty) = self.place_ty(destination) {
            self.expect_subtype(ty, output, "call destination");
        }
    }

    fn assert_message(&mut self, msg: &AssertKind) {
        let operands: Vec<&Operand> = match msg {
            AssertKind::BoundsCheck { len, index } => vec![len, index],
            AssertKind::Overflow(_, l, r) => vec![l, r],
            AssertKind::OverflowNeg(op)
            | AssertKind::DivisionByZero(op)
            | AssertKind::RemainderByZero(op) => vec![op],
        };
        for operand in operands {
            self.operand_ty(operand);
        }
    }

    /// Fails unless `actual` is `expected` but for the lifetimes function
    /// pointer types bind, which subtyping relates.
    fn expect_subtype(&mut self, expected: Ty, actual: Ty, what: &str) {
        if !self.same_but_for_binders(expected, actual) {
            self.expect_same(expected, actual, what);
        }
    }

    /// Whether `a` and `b` are the same type but for lifetimes, modulo
    /// normalization.
    fn same_but_for_binders(&mut self, a: Ty, b: Ty) -> bool {
        let a = self.env.normalize(self.cx, self.consts, a);
        let b = self.env.normalize(self.cx, self.consts, b);
        let a = bluing_ty::binder::erase_all_regions(&mut self.cx.interner, a);
        let b = bluing_ty::binder::erase_all_regions(&mut self.cx.interner, b);
        a == b
    }

    /// Fails unless `actual` is `expected`, modulo normalization.
    fn expect_same(&mut self, expected: Ty, actual: Ty, what: &str) {
        if expected == actual {
            return;
        }
        let expected_normalized = self.env.normalize(self.cx, self.consts, expected);
        let actual_normalized = self.env.normalize(self.cx, self.consts, actual);
        if expected_normalized != actual_normalized {
            let generics = self.env.generics();
            let message = format!(
                "{what} of type `{}` where `{}` is expected",
                self.cx.display(actual, Some(generics)),
                self.cx.display(expected, Some(generics))
            );
            self.fail(message);
        }
    }

    fn operand_ty(&mut self, operand: &Operand) -> Option<Ty> {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_ty(place),
            Operand::Constant(constant) => Some(constant.ty),
        }
    }

    /// The type of `place`, if every projection applies.
    fn place_ty(&mut self, place: &Place) -> Option<Ty> {
        let Some(decl) = self.body.local_decls.get(place.local.index()) else {
            self.fail(format!("_{} does not exist", place.local.0));
            return None;
        };
        let mut place_ty = PlaceTy::from_ty(decl.ty);
        for elem in &place.projection {
            if !self.projection_applies(place_ty, elem) {
                return None;
            }
            place_ty = place_ty.projection_ty(elem, &mut self.cx.interner);
        }
        Some(place_ty.ty)
    }

    fn projection_applies(&mut self, place_ty: PlaceTy, elem: &PlaceElem) -> bool {
        let kind = self.cx.interner.kind(place_ty.ty).clone();
        let applies = match (elem, &kind) {
            (PlaceElem::Deref, TyKind::Ref(..) | TyKind::RawPtr(..)) => place_ty.variant.is_none(),
            (PlaceElem::Field(index, ty), _) => return self.field_applies(place_ty, *index, *ty),
            (PlaceElem::Index(local), TyKind::Array(..) | TyKind::Slice(_)) => {
                let index_ty = self.body.local_decls.get(local.index()).map(|d| d.ty);
                index_ty.is_some_and(|ty| {
                    self.cx.interner.kind(ty) == &TyKind::Uint(bluing_ty::ty::UintTy::Usize)
                })
            }
            // As rustc's validator: from the end of a slice (never of an
            // array), at most `min_length` back; from the start, less.
            (
                PlaceElem::ConstantIndex {
                    offset,
                    min_length,
                    from_end: true,
                },
                TyKind::Slice(_),
            ) => offset <= min_length,
            (
                PlaceElem::ConstantIndex {
                    offset,
                    min_length,
                    from_end: false,
                },
                TyKind::Array(..) | TyKind::Slice(_),
            ) => offset < min_length,
            (PlaceElem::Subslice { from_end: true, .. }, TyKind::Slice(_)) => true,
            (
                PlaceElem::Subslice {
                    from,
                    to,
                    from_end: false,
                },
                TyKind::Array(_, Const::Value(len)),
            ) => from <= to && u128::from(*to) <= *len,
            (PlaceElem::Downcast(variant), TyKind::Adt(AdtId::Enum(id), _)) => {
                place_ty.variant.is_none() && self.cx.hir.variants[*variant].parent == *id
            }
            _ => false,
        };
        if !applies {
            self.fail(format!(
                "the projection {elem:?} does not apply to {kind:?}"
            ));
        }
        applies
    }

    fn field_applies(&mut self, place_ty: PlaceTy, index: usize, ty: Ty) -> bool {
        let actual = match (self.cx.interner.kind(place_ty.ty).clone(), place_ty.variant) {
            (TyKind::Tuple(list), None) => self.cx.interner.tys(list).get(index).copied(),
            (TyKind::Adt(AdtId::Struct(id), substs), None) => {
                let owner = FieldOwner::Struct(id);
                (index < bluing_typeck::field_count(self.cx.hir, owner)).then(|| {
                    self.env
                        .field_ty(self.cx, self.consts, owner, index, substs)
                })
            }
            (TyKind::Adt(AdtId::Enum(_), substs), Some(variant)) => {
                let owner = FieldOwner::Variant(variant);
                (index < bluing_typeck::field_count(self.cx.hir, owner)).then(|| {
                    self.env
                        .field_ty(self.cx, self.consts, owner, index, substs)
                })
            }
            _ => None,
        };
        match actual {
            Some(actual) => {
                self.expect_same(actual, ty, "field projection");
                true
            }
            None => {
                self.fail(format!("there is no field {index} to project to"));
                false
            }
        }
    }
}

/// The parameter and return types of a function pointer's signature.
fn sig_tys(cx: &TyCx<'_>, sig: FnSig) -> (Vec<Ty>, Ty) {
    let (inputs, output) = cx.interner.sig_parts(sig);
    (inputs.to_vec(), output)
}
