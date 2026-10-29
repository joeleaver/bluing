//! MIR the compiler makes, as rustc's `rustc_mir_transform/src/shim.rs`
//! does: `Clone::clone` for a type whose `Clone` the compiler provides
//! (`build_clone_shim`: a function item or pointer is copied, a tuple's
//! fields are cloned one by one, each clone's unwinding dropping the
//! fields cloned before it), and a constructor called as a function
//! (`build_adt_ctor`: its value built from its arguments).

use crate::mir::Spanned;
use bluing_hir::FnId;
use bluing_ty::ty::{AdtId, CallableId, GenericArg, Mutability, Region, Ty, TyKind};

use crate::interpret::Evaluator;
use crate::mir::{
    AggregateKind, BasicBlock, BasicBlockData, Body, BorrowKind, CallSource, Constant,
    ConstantValue, Local, LocalDecl, LocalInfo, MirOwner, Operand, Place, PlaceElem, RETURN_PLACE,
    Rvalue, SourceInfo, SourceScopeData, Statement, StatementKind, Terminator, TerminatorKind,
    UnwindAction, WithRetag,
};

/// The MIR of the constructor `ctor`, generic over its type's parameters
/// (rustc's `build_adt_ctor`): `_0 = Ctor(move _1, ..)`. rustc's passes up
/// to runtime MIR leave it as built.
pub fn build_adt_ctor(ev: &mut Evaluator<'_, '_>, ctor: CallableId) -> Body {
    let owner = MirOwner::Ctor(ctor);
    let substs = owner.env(ev.cx).identity_substs(ev.cx);
    let (inputs, output) = ev.env.callable_sig(ev.cx, ev.q, ctor, substs);
    let range = crate::check_consts::mir_owner_loc(ev.cx, owner).1;
    let source_info = SourceInfo::outermost(range);
    // The return place, then the arguments, which are not mutable (rustc's
    // `local_decls_for_sig`).
    let local = |ty, mutability| LocalDecl {
        mutability,
        ty,
        source_info,
        info: LocalInfo::Temp,
    };
    let local_decls: Vec<LocalDecl> = std::iter::once(local(output, Mutability::Mut))
        .chain(inputs.iter().map(|&ty| local(ty, Mutability::Not)))
        .collect();
    let (adt, variant) = match ctor {
        CallableId::StructCtor(id) => (AdtId::Struct(id), None),
        CallableId::VariantCtor(id) => (AdtId::Enum(ev.cx.hir.variants[id].parent), Some(id)),
        CallableId::Fn(_) => unreachable!("a function is no constructor"),
    };
    let fields = (1..=inputs.len())
        .map(|index| Operand::Move(Place::local(Local(index as u32))))
        .collect();
    let kind = AggregateKind::Adt {
        adt,
        variant,
        substs,
    };
    let statement = Statement {
        source_info,
        kind: StatementKind::Assign(
            Place::local(RETURN_PLACE),
            Rvalue::Aggregate(Box::new(kind), fields),
        ),
    };
    Body {
        owner,
        promoted: None,
        basic_blocks: vec![BasicBlockData {
            statements: vec![statement],
            terminator: Some(Terminator {
                source_info,
                kind: TerminatorKind::Return,
            }),
            is_cleanup: false,
        }],
        source_scopes: vec![SourceScopeData {
            range,
            parent: None,
            lint_root: None,
        }],
        local_decls,
        arg_count: inputs.len(),
        var_debug_info: Vec::new(),
        required_consts: Vec::new(),
        phase: crate::mir::MirPhase::Runtime,
    }
}

/// The shim of `clone` (`Clone::clone`) for `self_ty`.
pub fn build_clone_shim(ev: &mut Evaluator<'_, '_>, clone: FnId, self_ty: Ty) -> Body {
    let mut builder = CloneShimBuilder::new(ev, clone, self_ty);
    let dest = Place::local(RETURN_PLACE);
    let src = Place {
        local: Local(1),
        projection: vec![PlaceElem::Deref],
    };
    match ev.cx.interner.kind(self_ty).clone() {
        // Bluing's `std` has no impls of `Clone` for arrays or `!`, which
        // Rust's core has: for a `Copy` array (the clone shim's only
        // array) its impl copies, as `!`'s does.
        TyKind::FnDef(..) | TyKind::FnPtr(_) | TyKind::Array(..) | TyKind::Never => {
            builder.copy_shim()
        }
        TyKind::Tuple(list) => {
            let tys = ev.cx.interner.tys(list).to_vec();
            builder.tuple_like_shim(ev, dest, src, tys);
        }
        other => unreachable!("a clone shim for {other:?}, neither `Copy` nor an aggregate"),
    }
    let mut body = builder.body;
    crate::transform::shim_passes(&mut body, &mut ev.cx.interner);
    body
}

struct CloneShimBuilder {
    clone: FnId,
    body: Body,
    source_info: SourceInfo,
}

impl CloneShimBuilder {
    fn new(ev: &mut Evaluator<'_, '_>, clone: FnId, self_ty: Ty) -> Self {
        let range = ev.cx.hir.functions[clone].loc.range;
        let source_info = SourceInfo::outermost(range);
        let self_ref = ev
            .cx
            .interner
            .intern(TyKind::Ref(Region::Erased, self_ty, Mutability::Not));
        // `fn clone(&self) -> Self` for `self_ty`: the return place, then
        // the argument, which is not mutable.
        let local = |ty, mutability| LocalDecl {
            mutability,
            ty,
            source_info,
            info: LocalInfo::Temp,
        };
        let body = Body {
            owner: crate::mir::MirOwner::Body(bluing_hir::BodyOwner::Fn(clone)),
            promoted: None,
            basic_blocks: Vec::new(),
            source_scopes: vec![SourceScopeData {
                range,
                parent: None,
                lint_root: None,
            }],
            local_decls: vec![
                local(self_ty, Mutability::Mut),
                local(self_ref, Mutability::Not),
            ],
            arg_count: 1,
            var_debug_info: Vec::new(),
            required_consts: Vec::new(),
            phase: crate::mir::MirPhase::Runtime,
        };
        CloneShimBuilder {
            clone,
            body,
            source_info,
        }
    }

    fn block(
        &mut self,
        statements: Vec<Statement>,
        kind: TerminatorKind,
        is_cleanup: bool,
    ) -> BasicBlock {
        let block = BasicBlock(self.body.basic_blocks.len() as u32);
        self.body.basic_blocks.push(BasicBlockData {
            statements,
            terminator: Some(Terminator {
                source_info: self.source_info,
                kind,
            }),
            is_cleanup,
        });
        block
    }

    /// The index the block `offset` after the next one created will have.
    fn block_index_offset(&self, offset: usize) -> BasicBlock {
        BasicBlock((self.body.basic_blocks.len() + offset) as u32)
    }

    fn statement(&self, kind: StatementKind) -> Statement {
        Statement {
            source_info: self.source_info,
            kind,
        }
    }

    fn copy_shim(&mut self) {
        let rcvr = Place {
            local: Local(1),
            projection: vec![PlaceElem::Deref],
        };
        let ret = self.statement(StatementKind::Assign(
            Place::local(RETURN_PLACE),
            Rvalue::Use(Operand::Copy(rcvr), WithRetag::Yes),
        ));
        self.block(vec![ret], TerminatorKind::Return, false);
    }

    fn make_place(&mut self, mutability: Mutability, ty: Ty) -> Place {
        let local = Local(self.body.local_decls.len() as u32);
        self.body.local_decls.push(LocalDecl {
            mutability,
            ty,
            source_info: self.source_info,
            info: LocalInfo::Temp,
        });
        Place::local(local)
    }

    /// `let ref_loc: &ty = &src; dest = Clone::clone(move ref_loc);`
    fn make_clone_call(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        dest: Place,
        src: Place,
        ty: Ty,
        next: BasicBlock,
        cleanup: BasicBlock,
    ) {
        let substs = ev.cx.interner.substs(vec![GenericArg::Ty(ty)]);
        let func_ty = ev
            .cx
            .interner
            .intern(TyKind::FnDef(CallableId::Fn(self.clone), substs));
        let func = Operand::Constant(Box::new(Constant {
            ty: func_ty,
            value: ConstantValue::ZeroSized,
        }));
        let ref_ty = ev
            .cx
            .interner
            .intern(TyKind::Ref(Region::Erased, ty, Mutability::Not));
        let ref_loc = self.make_place(Mutability::Not, ref_ty);
        let statement = self.statement(StatementKind::Assign(
            ref_loc.clone(),
            Rvalue::Ref(BorrowKind::Shared, src),
        ));
        self.block(
            vec![statement],
            TerminatorKind::Call {
                func,
                // rustc's shim gives the shim's span.
                args: vec![Spanned {
                    node: Operand::Move(ref_loc),
                    range: self.source_info.range,
                }],
                destination: dest,
                target: Some(next),
                unwind: UnwindAction::Cleanup(cleanup),
                source: CallSource::Normal,
            },
            false,
        );
    }

    /// Two blocks per field (its clone, and the cleanup dropping it if a
    /// later clone unwinds), then one going to `target`.
    fn clone_fields(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        dest: Place,
        src: Place,
        target: BasicBlock,
        mut unwind: BasicBlock,
        tys: Vec<Ty>,
    ) -> BasicBlock {
        for (i, ty) in tys.into_iter().enumerate() {
            let field = |place: &Place| {
                let mut place = place.clone();
                place.projection.push(PlaceElem::Field(i, ty));
                place
            };
            let src_field = field(&src);
            let dest_field = field(&dest);
            let next_unwind = self.block_index_offset(1);
            let next_block = self.block_index_offset(2);
            self.make_clone_call(ev, dest_field.clone(), src_field, ty, next_block, unwind);
            self.block(
                Vec::new(),
                TerminatorKind::Drop {
                    place: dest_field,
                    target: unwind,
                    unwind: UnwindAction::Terminate,
                    replace: false,
                },
                true,
            );
            unwind = next_unwind;
        }
        self.block(Vec::new(), TerminatorKind::Goto { target }, false);
        unwind
    }

    fn tuple_like_shim(
        &mut self,
        ev: &mut Evaluator<'_, '_>,
        dest: Place,
        src: Place,
        tys: Vec<Ty>,
    ) {
        let first = self.block_index_offset(3);
        self.block(Vec::new(), TerminatorKind::Goto { target: first }, false);
        let unwind = self.block(Vec::new(), TerminatorKind::UnwindResume, true);
        let target = self.block(Vec::new(), TerminatorKind::Return, false);
        self.clone_fields(ev, dest, src, target, unwind, tys);
    }
}
