//! Moving promotable borrows into their own bodies, as rustc's
//! `Promoter`: the promoted body computes the borrowed temporary (and the
//! temporaries its value is computed from) and returns the borrow; where
//! the borrow was, the body borrows through a reference to the promoted
//! constant. A temporary used more than once is copied rather than moved
//! out, so its other uses keep it.

use bluing_base::TextRange;
use bluing_ty::TyCx;
use bluing_ty::ty::{Mutability, Region, Substs, TyKind};

use super::{LocalKind, TempState, local_kind};
use crate::mir::visit::MutVisitor;
use crate::mir::{
    BasicBlock, BasicBlockData, Body, BorrowKind, Constant, ConstantValue, Local, LocalDecl,
    LocalInfo, Location, Operand, Place, PlaceElem, Promoted, RETURN_PLACE, Rvalue, SourceInfo,
    SourceScopeData, Statement, StatementKind, Terminator, TerminatorKind, UnwindAction, WithRetag,
};

struct Promoter<'p, 'cx> {
    cx: &'p mut TyCx<'cx>,
    source: &'p mut Body,
    promoted: Body,
    /// Where the promoted body comes from (the candidate's statement).
    range: TextRange,
    temps: &'p mut Vec<TempState>,
    /// The statements to insert into the source body, each before its
    /// location.
    extra_statements: &'p mut Vec<(Location, Statement)>,
    /// The promoted body's constants that may fail to evaluate.
    required_consts: Vec<Constant>,
    /// Whether the temporaries being promoted stay in the source body too
    /// (copied, as something else there uses them).
    keep_original: bool,
    /// Whether the promoted body calls a function, so it may fail to
    /// evaluate and the source body requires it.
    add_to_required: bool,
}

/// A temporary of type `ty`, as rustc declares the promoted body's.
fn temp_decl(ty: bluing_ty::ty::Ty, range: TextRange) -> LocalDecl {
    LocalDecl {
        mutability: Mutability::Mut,
        ty,
        source_info: SourceInfo::outermost(range),
        info: LocalInfo::Temp,
    }
}

impl Promoter<'_, '_> {
    fn new_block(&mut self) -> BasicBlock {
        let block = BasicBlock(self.promoted.basic_blocks.len() as u32);
        self.promoted.basic_blocks.push(BasicBlockData {
            statements: Vec::new(),
            terminator: Some(Terminator {
                source_info: SourceInfo::outermost(self.range),
                kind: TerminatorKind::Return,
            }),
            is_cleanup: false,
        });
        block
    }

    fn assign(&mut self, dest: Local, rvalue: Rvalue, range: TextRange) {
        let last = self.promoted.basic_blocks.last_mut().expect("a block");
        last.statements.push(Statement {
            source_info: SourceInfo::outermost(range),
            kind: StatementKind::Assign(Place::local(dest), rvalue),
        });
    }

    /// Copies what assigns `temp` into the promoted body (moving it out of
    /// the source body unless it stays), with the temporaries it uses;
    /// returns the promoted body's local for it.
    fn promote_temp(&mut self, temp: Local) -> Local {
        let old_keep_original = self.keep_original;
        let location = match self.temps[temp.index()] {
            TempState::Defined { location, uses, .. } if uses > 0 => {
                if uses > 1 {
                    self.keep_original = true;
                }
                location
            }
            state => unreachable!("_{} is not promotable: {state:?}", temp.0),
        };
        if !self.keep_original {
            self.temps[temp.index()] = TempState::PromotedOut;
        }
        let new_temp = Local(self.promoted.local_decls.len() as u32);
        let decl = self.source.local(temp);
        let decl = temp_decl(decl.ty, decl.source_info.range);
        self.promoted.local_decls.push(decl);

        let block = &mut self.source.basic_blocks[location.block.index()];
        if location.statement_index < block.statements.len() {
            let statement = &mut block.statements[location.statement_index];
            let StatementKind::Assign(_, rvalue) = &mut statement.kind else {
                unreachable!("a temporary is assigned");
            };
            let range = statement.source_info.range;
            let mut rvalue = if self.keep_original {
                rvalue.clone()
            } else {
                let unit = Constant {
                    ty: self.cx.interner.unit(),
                    value: ConstantValue::ZeroSized,
                };
                std::mem::replace(
                    rvalue,
                    Rvalue::Use(Operand::Constant(Box::new(unit)), WithRetag::Yes),
                )
            };
            self.visit_rvalue(&mut rvalue);
            self.assign(new_temp, rvalue, range);
        } else {
            let terminator = block
                .terminator
                .as_mut()
                .expect("every block is terminated");
            let kind = if self.keep_original {
                terminator.kind.clone()
            } else {
                let TerminatorKind::Call {
                    target: Some(target),
                    ..
                } = terminator.kind
                else {
                    unreachable!("a temporary is a call's result");
                };
                std::mem::replace(&mut terminator.kind, TerminatorKind::Goto { target })
            };
            let range = terminator.source_info.range;
            let TerminatorKind::Call {
                mut func,
                mut args,
                source,
                ..
            } = kind
            else {
                unreachable!("a temporary is a call's result");
            };
            // The call may fail, which must not go unseen.
            self.add_to_required = true;
            self.visit_operand(&mut func);
            for arg in &mut args {
                self.visit_operand(&mut arg.node);
            }
            let last = self.promoted.basic_blocks.len() - 1;
            let new_target = self.new_block();
            self.promoted.basic_blocks[last].terminator = Some(Terminator {
                source_info: SourceInfo::outermost(range),
                kind: TerminatorKind::Call {
                    func,
                    args,
                    destination: Place::local(new_temp),
                    target: Some(new_target),
                    unwind: UnwindAction::Continue,
                    source,
                },
            });
        }
        self.keep_original = old_keep_original;
        new_temp
    }

    /// The promoted body of the borrow at `candidate`, the `index`th of
    /// the source body; the borrow there becomes one through the promoted
    /// constant.
    fn promote_candidate(mut self, candidate: Location, index: Promoted, substs: Substs) -> Body {
        let owner = self.source.owner.body();
        let statement = &mut self.source.basic_blocks[candidate.block.index()].statements
            [candidate.statement_index];
        let source_info = statement.source_info;
        let StatementKind::Assign(_, Rvalue::Ref(kind, place)) = &mut statement.kind else {
            unreachable!("a candidate is a borrow");
        };
        let kind = *kind;
        // The borrow is of a part of the local, which is what is promoted.
        let ty = self.source.local_decls[place.local.index()].ty;
        let mutability = match kind {
            BorrowKind::Mut { .. } => Mutability::Mut,
            BorrowKind::Shared | BorrowKind::Fake(_) => Mutability::Not,
        };
        let ref_ty = self
            .cx
            .interner
            .intern(TyKind::Ref(Region::Erased, ty, mutability));
        place.projection.insert(0, PlaceElem::Deref);
        // A local for the reference to the promoted constant, as `*r`
        // needs `r` to be a local.
        let promoted_ref = Local(self.source.local_decls.len() as u32);
        let original = std::mem::replace(&mut place.local, promoted_ref);
        self.source.local_decls.push(LocalDecl {
            mutability: Mutability::Mut,
            ty: ref_ty,
            source_info,
            info: LocalInfo::Temp,
        });
        self.temps.push(TempState::Unpromotable);
        let operand = Constant {
            ty: ref_ty,
            value: ConstantValue::Promoted {
                owner,
                index,
                substs,
            },
        };
        self.extra_statements.push((
            candidate,
            Statement {
                source_info,
                kind: StatementKind::Assign(
                    Place::local(promoted_ref),
                    Rvalue::Use(Operand::Constant(Box::new(operand.clone())), WithRetag::Yes),
                ),
            },
        ));
        self.promoted.local_decls[0] = temp_decl(ref_ty, source_info.range);
        self.range = source_info.range;
        let mut rvalue = Rvalue::Ref(kind, Place::local(original));
        let start = self.new_block();
        debug_assert_eq!(start, BasicBlock(0));
        self.visit_rvalue(&mut rvalue);
        let range = self.range;
        self.assign(RETURN_PLACE, rvalue, range);
        if self.add_to_required {
            self.source.required_consts.push(operand);
        }
        self.promoted.required_consts = self.required_consts;
        self.promoted
    }
}

impl MutVisitor for Promoter<'_, '_> {
    /// Each temporary becomes its promoted copy.
    fn visit_local(&mut self, local: &mut Local) {
        if local_kind(self.source, *local) == LocalKind::Temp {
            *local = self.promote_temp(*local);
        }
    }

    fn visit_constant(&mut self, constant: &Constant) {
        if crate::transform::is_required(constant) {
            self.required_consts.push(constant.clone());
        }
    }
}

/// Promotes `candidates` (those validated) out of `body`: the promoted
/// bodies, the last candidate's first (so one inside another is promoted
/// with it). What assigned the temporaries moved out goes.
pub fn promote_candidates(
    cx: &mut TyCx<'_>,
    body: &mut Body,
    mut temps: Vec<TempState>,
    candidates: Vec<Location>,
    substs: Substs,
) -> Vec<Body> {
    let mut promotions = Vec::new();
    let mut extra_statements = Vec::new();
    for candidate in candidates.into_iter().rev() {
        let statement = &body.block(candidate.block).statements[candidate.statement_index];
        if let StatementKind::Assign(place, _) = &statement.kind
            && let Some(local) = place.as_local()
            && temps[local.index()] == TempState::PromotedOut
        {
            // Promoted with another.
            continue;
        }
        let scope = body.source_scopes[statement.source_info.scope.index()].clone();
        let never = cx.interner.intern(TyKind::Never);
        let promoted = Body {
            owner: body.owner,
            promoted: None,
            basic_blocks: Vec::new(),
            source_scopes: vec![SourceScopeData {
                parent: None,
                ..scope
            }],
            // The return place, typed once the candidate is known.
            local_decls: vec![temp_decl(never, statement.source_info.range)],
            arg_count: 0,
            var_debug_info: Vec::new(),
            required_consts: Vec::new(),
            phase: crate::mir::MirPhase::Analysis,
        };
        let index = Promoted(promotions.len() as u32);
        let promoter = Promoter {
            cx,
            range: statement.source_info.range,
            source: body,
            promoted,
            temps: &mut temps,
            extra_statements: &mut extra_statements,
            required_consts: Vec::new(),
            keep_original: false,
            add_to_required: false,
        };
        let mut promoted = promoter.promote_candidate(candidate, index, substs);
        promoted.promoted = Some(index);
        promotions.push(promoted);
    }
    // Inserted from the last location, so the others stay where they are.
    extra_statements.sort_by_key(|&(location, _)| std::cmp::Reverse(location));
    for (location, statement) in extra_statements {
        body.basic_blocks[location.block.index()]
            .statements
            .insert(location.statement_index, statement);
    }
    // What assigns, keeps alive or drops a temporary moved out goes.
    let promoted_out = |local: Local| temps[local.index()] == TempState::PromotedOut;
    for block in &mut body.basic_blocks {
        block.statements.retain(|statement| match &statement.kind {
            StatementKind::Assign(place, _) => !place.as_local().is_some_and(promoted_out),
            &StatementKind::StorageLive(local) | &StatementKind::StorageDead(local) => {
                !promoted_out(local)
            }
            _ => true,
        });
        let terminator = block
            .terminator
            .as_mut()
            .expect("every block is terminated");
        if let TerminatorKind::Drop { place, target, .. } = &terminator.kind
            && place.as_local().is_some_and(promoted_out)
        {
            terminator.kind = TerminatorKind::Goto { target: *target };
        }
    }
    promotions
}
