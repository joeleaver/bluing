//! Changes to a body collected while it is read, then applied at once, as
//! rustc's `MirPatch`: new locals and blocks numbered after the body's,
//! statements inserted before a location (in the order they were added),
//! and terminators replaced.

use bluing_base::TextRange;
use rustc_hash::FxHashMap;

use crate::mir::{
    BasicBlock, BasicBlockData, Body, Local, LocalDecl, LocalInfo, Location, Place, Rvalue,
    SourceInfo, Statement, StatementKind, Terminator, TerminatorKind,
};
use bluing_ty::ty::{Mutability, Ty};

pub struct MirPatch {
    term_patch_map: FxHashMap<BasicBlock, TerminatorKind>,
    new_blocks: Vec<BasicBlockData>,
    new_statements: Vec<(Location, StatementKind)>,
    new_locals: Vec<LocalDecl>,
    resume_block: Option<BasicBlock>,
    unreachable_cleanup_block: Option<BasicBlock>,
    /// Where the body is, for blocks that come from no statement.
    body_range: TextRange,
    next_local: usize,
    next_block: usize,
}

impl MirPatch {
    pub fn new(body: &Body) -> Self {
        let mut patch = MirPatch {
            term_patch_map: FxHashMap::default(),
            new_blocks: Vec::new(),
            new_statements: Vec::new(),
            new_locals: Vec::new(),
            resume_block: None,
            unreachable_cleanup_block: None,
            body_range: body.source_scopes[0].range,
            next_local: body.local_decls.len(),
            next_block: body.basic_blocks.len(),
        };
        // The blocks of the body that do only that are reused.
        for (index, block) in body.basic_blocks.iter().enumerate() {
            let block_id = BasicBlock(index as u32);
            if !block.statements.is_empty() {
                continue;
            }
            match block.terminator().kind {
                TerminatorKind::UnwindResume => patch.resume_block = Some(block_id),
                TerminatorKind::Unreachable if block.is_cleanup => {
                    patch.unreachable_cleanup_block = Some(block_id);
                }
                _ => {}
            }
        }
        patch
    }

    /// A cleanup block that continues unwinding.
    pub fn resume_block(&mut self) -> BasicBlock {
        if let Some(block) = self.resume_block {
            return block;
        }
        let block = self.new_block(BasicBlockData {
            statements: Vec::new(),
            terminator: Some(Terminator {
                source_info: SourceInfo::outermost(self.body_range),
                kind: TerminatorKind::UnwindResume,
            }),
            is_cleanup: true,
        });
        self.resume_block = Some(block);
        block
    }

    /// A cleanup block no unwinding reaches.
    pub fn unreachable_cleanup_block(&mut self) -> BasicBlock {
        if let Some(block) = self.unreachable_cleanup_block {
            return block;
        }
        let block = self.new_block(BasicBlockData {
            statements: Vec::new(),
            terminator: Some(Terminator {
                source_info: SourceInfo::outermost(self.body_range),
                kind: TerminatorKind::Unreachable,
            }),
            is_cleanup: true,
        });
        self.unreachable_cleanup_block = Some(block);
        block
    }

    /// A new temporary of type `ty`, from `range`.
    pub fn new_temp(&mut self, ty: Ty, range: TextRange) -> Local {
        self.new_local_with_info(ty, range, LocalInfo::Temp)
    }

    pub fn new_local_with_info(&mut self, ty: Ty, range: TextRange, info: LocalInfo) -> Local {
        let local = Local((self.next_local + self.new_locals.len()) as u32);
        self.new_locals.push(LocalDecl {
            mutability: Mutability::Mut,
            ty,
            source_info: SourceInfo::outermost(range),
            info,
        });
        local
    }

    /// The type of local `local`, a new one.
    pub fn local_ty(&self, local: Local) -> Ty {
        self.new_locals[local.index() - self.next_local].ty
    }

    pub fn new_block(&mut self, data: BasicBlockData) -> BasicBlock {
        let block = BasicBlock((self.next_block + self.new_blocks.len()) as u32);
        self.new_blocks.push(data);
        block
    }

    pub fn patch_terminator(&mut self, block: BasicBlock, new: TerminatorKind) {
        assert!(
            self.term_patch_map.insert(block, new).is_none(),
            "a terminator is patched once"
        );
    }

    /// Inserts `statement` before `location` (after those added before).
    pub fn add_statement(&mut self, location: Location, statement: StatementKind) {
        self.new_statements.push((location, statement));
    }

    pub fn add_assign(&mut self, location: Location, place: Place, rvalue: Rvalue) {
        self.add_statement(location, StatementKind::Assign(place, rvalue));
    }

    pub fn apply(self, body: &mut Body) {
        debug_assert_eq!(self.next_block, body.basic_blocks.len());
        body.basic_blocks.extend(self.new_blocks);
        body.local_decls.extend(self.new_locals);
        let mut new_statements = self.new_statements;
        new_statements.sort_by_key(|&(location, _)| location);
        let mut delta = 0;
        let mut last_block = BasicBlock(0);
        for (mut location, kind) in new_statements {
            if location.block != last_block {
                delta = 0;
                last_block = location.block;
            }
            location.statement_index += delta;
            let data = &mut body.basic_blocks[location.block.index()];
            let source_info = source_info_for_index(data, location);
            data.statements
                .insert(location.statement_index, Statement { source_info, kind });
            delta += 1;
        }
        for (block, kind) in self.term_patch_map {
            let data = &mut body.basic_blocks[block.index()];
            if let TerminatorKind::Unreachable = kind {
                data.statements.clear();
            }
            data.terminator
                .as_mut()
                .expect("every block is terminated")
                .kind = kind;
        }
    }
}

fn source_info_for_index(data: &BasicBlockData, location: Location) -> SourceInfo {
    match data.statements.get(location.statement_index) {
        Some(statement) => statement.source_info,
        None => data.terminator().source_info,
    }
}
