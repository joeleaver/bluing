//! The interpreter: a stack of frames, each running a body's MIR with its
//! generic arguments, over memory local to the evaluation. It counts its
//! steps as rustc does, for the `long_running_const_eval` lint.

use std::rc::Rc;

use bluing_base::lint::{Level, Lint};
use bluing_base::{Diagnostic, FileId, Severity, TextRange};
use bluing_hir::body::BodyOwner;
use bluing_hir::{ConstId, StaticId};
use bluing_ty::layout::Layout;
use bluing_ty::ty::{Substs, Ty};

use super::error::{EvalError, EvalResult};
use super::intern::InternKind;
use super::memory::Memory;
use super::place::Place;
use super::value::{AllocId, Pointer, Provenance};
use super::{ConstValue, Evaluator, Failure};
use crate::mir::{BasicBlock, Body, Local, Promoted};

/// After this many steps, `long_running_const_eval` fires (it is denied by
/// default, which stops the evaluation).
const LINT_STEP_LIMIT: usize = 2_000_000;
/// After this many steps, an evaluation the lint did not stop warns at
/// each power of two.
const PROGRESS_START: usize = 4_000_000;

/// A function, constant or static (or a constant promoted out of one)
/// being evaluated.
pub struct Frame {
    pub owner: BodyOwner,
    pub body: Rc<Body>,
    /// The generic arguments the body runs with.
    pub substs: Substs,
    /// The memory of each local, `None` while it is dead. The return
    /// place `_0` is the frame's own, copied to `return_place` when the
    /// frame returns.
    pub locals: Vec<Option<Place>>,
    /// Where the caller wants the result.
    pub return_place: Place,
    pub block: BasicBlock,
    pub statement: usize,
    /// Where the caller continues, if it does: `None` for the root frame
    /// or a call that cannot return.
    pub return_to: Option<BasicBlock>,
    counters: Rc<Vec<bool>>,
}

pub struct Interp<'i, 'e, 'cx> {
    pub ev: &'i mut Evaluator<'e, 'cx>,
    pub memory: Memory,
    pub stack: Vec<Frame>,
    steps: usize,
    /// In a static's initializer: the static's allocation, which nothing
    /// may read through a pointer before it is done.
    pub static_root: Option<AllocId>,
    /// Whether mutable global memory may be read (statics may).
    pub can_access_mut_global: bool,
}

impl<'i, 'e, 'cx> Interp<'i, 'e, 'cx> {
    /// An interpreter with no frame yet: for evaluating constants, or for
    /// the operations on values the known-panics lint does.
    pub(crate) fn new(ev: &'i mut Evaluator<'e, 'cx>) -> Self {
        Interp {
            ev,
            memory: Memory::default(),
            stack: Vec::new(),
            steps: 0,
            static_root: None,
            can_access_mut_global: false,
        }
    }

    pub fn evaluate_const(
        ev: &'i mut Evaluator<'e, 'cx>,
        id: ConstId,
        substs: Substs,
    ) -> Result<ConstValue, Failure> {
        let ty = ev.cx.items.const_tys[id];
        Interp::evaluate_const_body(ev, BodyOwner::Const(id), ty, substs)
    }

    /// Evaluates the body of constant `owner`, of type `ty` (before
    /// substituting `substs`).
    pub fn evaluate_const_body(
        ev: &'i mut Evaluator<'e, 'cx>,
        owner: BodyOwner,
        ty: Ty,
        substs: Substs,
    ) -> Result<ConstValue, Failure> {
        let mir = ev
            .evaluable_mir(owner, |_| {
                "evaluating a constant of another crate".to_owned()
            })
            .map_err(|error| Failure { error, at: None })?;
        let mut interp = Interp::new(ev);
        let result = (|| {
            let ty = interp.monomorphize_with(ty, substs);
            let ret = interp.allocate(ty)?;
            interp.push_frame(
                owner,
                mir.body.clone(),
                substs,
                ret.clone(),
                Vec::new(),
                None,
            )?;
            interp.run()?;
            let alloc = interp.intern(&ret, InternKind::Constant)?;
            Ok(ConstValue { alloc, ty })
        })();
        result.map_err(|error| interp.failure(error))
    }

    pub fn evaluate_static(
        ev: &'i mut Evaluator<'e, 'cx>,
        id: StaticId,
    ) -> Result<AllocId, Failure> {
        let owner = BodyOwner::Static(id);
        let mir = ev
            .evaluable_mir(owner, |_| "evaluating a static of another crate".to_owned())
            .map_err(|error| Failure { error, at: None })?;
        let alloc = ev.q.eval.globals.static_alloc(id);
        let is_mut = ev.cx.hir.statics[id].is_mut;
        let mut interp = Interp::new(ev);
        interp.static_root = Some(alloc);
        interp.can_access_mut_global = true;
        let result = (|| {
            let ty = interp.ev.cx.items.static_tys[id];
            let substs = interp.ev.cx.interner.substs(Vec::new());
            let ty = interp.monomorphize_with(ty, substs);
            let ret = interp.allocate_as(ty, alloc)?;
            interp.push_frame(
                owner,
                mir.body.clone(),
                substs,
                ret.clone(),
                Vec::new(),
                None,
            )?;
            interp.run()?;
            interp.intern(&ret, InternKind::Static { is_mut })?;
            Ok(alloc)
        })();
        result.map_err(|error| interp.failure(error))
    }

    /// Evaluates the `index`th constant promoted out of `owner`'s body,
    /// with `owner`'s generic arguments `substs`. One promoted out of a
    /// static may read mutable statics, as the static may.
    pub fn evaluate_promoted(
        ev: &'i mut Evaluator<'e, 'cx>,
        owner: BodyOwner,
        index: Promoted,
        substs: Substs,
    ) -> Result<ConstValue, Failure> {
        let mir = ev
            .evaluable_mir(owner, |_| {
                "evaluating a constant of another crate".to_owned()
            })
            .map_err(|error| Failure { error, at: None })?;
        let body = mir.promoted[index.index()].clone();
        let mut interp = Interp::new(ev);
        interp.can_access_mut_global = matches!(owner, BodyOwner::Static(_));
        let result = (|| {
            let ty = interp.monomorphize_with(body.return_ty(), substs);
            let ret = interp.allocate(ty)?;
            interp.push_frame(owner, body, substs, ret.clone(), Vec::new(), None)?;
            interp.run()?;
            let alloc = interp.intern(&ret, InternKind::Promoted)?;
            Ok(ConstValue { alloc, ty })
        })();
        result.map_err(|error| interp.failure(error))
    }

    /// `error`, located where the root frame was.
    fn failure(&self, error: EvalError) -> Failure {
        let at = self.stack.first().map(|frame| self.frame_location(frame));
        Failure { error, at }
    }

    /// The file and range of what `frame` is at.
    pub fn frame_location(&self, frame: &Frame) -> (FileId, TextRange) {
        let block = &frame.body.basic_blocks[frame.block.index()];
        let range = match block.statements.get(frame.statement) {
            Some(statement) => statement.source_info.range,
            None => block.terminator().source_info.range,
        };
        (self.ev.owner_loc(frame.owner).0, range)
    }

    /// Pushes a frame for `body`, with the caller's place `ret` for its
    /// result and its argument values already in places; then evaluates
    /// the constants the body requires, as rustc does, so one that fails
    /// fails the call even where it is not used.
    pub fn push_frame(
        &mut self,
        owner: BodyOwner,
        body: Rc<Body>,
        substs: Substs,
        ret: Place,
        args: Vec<Place>,
        return_to: Option<BasicBlock>,
    ) -> EvalResult<()> {
        let counters = self.ev.counters(owner, &body);
        let always_live = body.always_storage_live_locals();
        let ret_ty = self.monomorphize_with(body.local_decls[0].ty, substs);
        let ret_local = self.allocate(ret_ty)?;
        let mut frame = Frame {
            owner,
            body: body.clone(),
            substs,
            locals: vec![None; body.local_decls.len()],
            return_place: ret,
            block: BasicBlock(0),
            statement: 0,
            return_to,
            counters,
        };
        frame.locals[0] = Some(ret_local);
        for (index, arg) in args.into_iter().enumerate() {
            frame.locals[index + 1] = Some(arg);
        }
        self.stack.push(frame);
        let locals = always_live.iter().enumerate().skip(body.arg_count + 1);
        for (index, _) in locals.filter(|&(_, &live)| live) {
            self.storage_live(Local(index as u32))?;
        }
        for constant in &body.required_consts {
            self.eval_required_const(constant)?;
        }
        Ok(())
    }

    /// Runs until the root frame returns.
    fn run(&mut self) -> EvalResult<()> {
        while let Some(frame) = self.stack.last() {
            let body = frame.body.clone();
            let block = &body.basic_blocks[frame.block.index()];
            if let Some(statement) = block.statements.get(frame.statement) {
                let kind = &statement.kind;
                self.statement(kind)?;
                self.stack.last_mut().expect("a frame").statement += 1;
            } else {
                if frame.counters[frame.block.index()] {
                    self.count_step()?;
                }
                let kind = &block.terminator().kind;
                self.terminator(kind)?;
            }
        }
        Ok(())
    }

    /// Counts a step: past the limit, `long_running_const_eval` fires
    /// where the innermost frame is, at the level where the root frame is
    /// (as rustc's), and stops the evaluation where it is an error.
    fn count_step(&mut self) -> EvalResult<()> {
        self.steps += 1;
        if self.steps == LINT_STEP_LIMIT {
            let root = self.stack.first().expect("a frame");
            let node = self.frame_location(root);
            let (file, range) = self.frame_location(self.frame());
            let level = self
                .ev
                .q
                .lints
                .level_at(Lint::LongRunningConstEval, node.0, node.1);
            let mut lint = Diagnostic::lint(
                file,
                range,
                Lint::LongRunningConstEval,
                "constant evaluation is taking a long time",
            );
            lint.lint_node = Some(node);
            self.ev.q.diagnostics.push(lint);
            if level >= Level::Deny {
                return Err(EvalError::StoppedByLint);
            }
        } else if self.steps > PROGRESS_START && self.steps.is_power_of_two() {
            let (file, range) = self.frame_location(self.frame());
            let mut warning = Diagnostic::new(
                file,
                range,
                bluing_base::Code::ConstEval,
                "constant evaluation is taking a long time",
            );
            warning.severity = Severity::Warning;
            self.ev.q.diagnostics.push(warning);
        }
        Ok(())
    }

    pub fn frame(&self) -> &Frame {
        self.stack.last().expect("a frame")
    }

    pub fn frame_mut(&mut self) -> &mut Frame {
        self.stack.last_mut().expect("a frame")
    }

    /// `ty` of the current frame's body, for its generic arguments.
    pub fn monomorphize(&mut self, ty: Ty) -> Ty {
        let substs = self.frame().substs;
        self.monomorphize_with(ty, substs)
    }

    pub fn monomorphize_with(&mut self, ty: Ty, substs: Substs) -> Ty {
        if let Some(&done) = self.ev.q.eval.monomorphized.get(&(ty, substs)) {
            return done;
        }
        let substituted = bluing_ty::fold::subst(&mut self.ev.cx.interner, ty, substs);
        let done = self.ev.env.normalize(self.ev.cx, self.ev.q, substituted);
        // A type with parameters is normalized in the evaluation's
        // environment, which another evaluation's may not be.
        if !super::ty_has_params(self.ev.cx, done) {
            self.ev.q.eval.monomorphized.insert((ty, substs), done);
        }
        done
    }

    pub fn layout_of(&mut self, ty: Ty) -> EvalResult<Rc<Layout>> {
        if let Some(layout) = self.ev.q.eval.layouts.get(&ty) {
            return Ok(layout.clone());
        }
        let generic = super::ty_has_params(self.ev.cx, ty);
        let layout =
            self.ev
                .env
                .layout_of(self.ev.cx, self.ev.q, ty)
                .map_err(|error| match error {
                    bluing_ty::layout::LayoutError::SizeOverflow(ty) => {
                        EvalError::SizeOverflow(self.ev.cx.display(ty, None))
                    }
                    // rustc's `LayoutError::TooGeneric`.
                    bluing_ty::layout::LayoutError::Unknown(_) if generic => EvalError::TooGeneric,
                    _ => EvalError::NotYetSupported(format!(
                        "evaluating a value of type `{}`",
                        self.ev.cx.display(ty, None)
                    )),
                })?;
        if !generic {
            self.ev.q.eval.layouts.insert(ty, layout.clone());
        }
        Ok(layout)
    }

    /// New local memory for a value of `ty`.
    pub fn allocate(&mut self, ty: Ty) -> EvalResult<Place> {
        let id = self.ev.q.eval.globals.fresh_id();
        self.allocate_as(ty, id)
    }

    /// Local memory for a value of `ty`, as allocation `id`.
    fn allocate_as(&mut self, ty: Ty, id: AllocId) -> EvalResult<Place> {
        let layout = self.layout_of(ty)?;
        let alloc = super::memory::Allocation::uninit(layout.size, layout.align);
        self.memory.allocs.insert(id, alloc);
        Ok(Place {
            ptr: Pointer::new(Provenance::new(id), 0),
            meta: None,
            ty,
            layout,
        })
    }

    /// Makes `local` of the current frame live, with uninitialized memory.
    pub fn storage_live(&mut self, local: Local) -> EvalResult<()> {
        let ty = self.frame().body.local_decls[local.index()].ty;
        let ty = self.monomorphize(ty);
        let place = self.allocate(ty)?;
        let old = self.frame_mut().locals[local.index()].replace(place);
        if let Some(old) = old {
            self.deallocate(&old);
        }
        Ok(())
    }

    /// Makes `local` of the current frame dead: its memory is freed.
    pub fn storage_dead(&mut self, local: Local) {
        if let Some(place) = self.frame_mut().locals[local.index()].take() {
            self.deallocate(&place);
        }
    }

    pub fn deallocate(&mut self, place: &Place) {
        if let Some(provenance) = place.ptr.provenance {
            self.memory.allocs.remove(&provenance.alloc);
        }
    }

    /// Pops the current frame, copies its result to the caller's place
    /// (once the frame is gone, as rustc does: a static's frame may not
    /// access the static, but its result goes there), its locals die, and
    /// continues in the caller, if there is one. The root frame's locals
    /// stay: the final value may point to them (temporaries whose lifetime
    /// was extended), and interning keeps what it points to.
    pub fn pop_frame(&mut self) -> EvalResult<()> {
        let frame = self.stack.pop().expect("a frame");
        let ret_local = frame.locals[0].clone().expect("the return place is live");
        self.copy_op(&super::operand::Op::Place(ret_local), &frame.return_place)?;
        if !self.stack.is_empty() {
            for place in frame.locals.iter().flatten() {
                self.deallocate(place);
            }
        }
        if let Some(caller) = self.stack.last_mut()
            && let Some(target) = frame.return_to
        {
            caller.block = target;
            caller.statement = 0;
        }
        Ok(())
    }
}
