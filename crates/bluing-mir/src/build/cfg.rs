//! The control-flow graph being built.

use crate::mir::{
    BasicBlock, BasicBlockData, Constant, ConstantValue, FakeReadCause, Operand, Place, Rvalue,
    SourceInfo, Statement, StatementKind, Terminator, TerminatorKind, WithRetag,
};

#[derive(Default)]
pub(super) struct Cfg {
    pub(super) basic_blocks: Vec<BasicBlockData>,
}

impl Cfg {
    pub(super) fn block_data(&self, block: BasicBlock) -> &BasicBlockData {
        &self.basic_blocks[block.index()]
    }

    pub(super) fn block_data_mut(&mut self, block: BasicBlock) -> &mut BasicBlockData {
        &mut self.basic_blocks[block.index()]
    }

    pub(super) fn start_new_block(&mut self) -> BasicBlock {
        let block = BasicBlock(self.basic_blocks.len() as u32);
        self.basic_blocks.push(BasicBlockData::default());
        block
    }

    pub(super) fn start_new_cleanup_block(&mut self) -> BasicBlock {
        let block = self.start_new_block();
        self.block_data_mut(block).is_cleanup = true;
        block
    }

    pub(super) fn push(&mut self, block: BasicBlock, source_info: SourceInfo, kind: StatementKind) {
        self.block_data_mut(block)
            .statements
            .push(Statement { source_info, kind });
    }

    pub(super) fn push_assign(
        &mut self,
        block: BasicBlock,
        source_info: SourceInfo,
        place: Place,
        rvalue: Rvalue,
    ) {
        self.push(block, source_info, StatementKind::Assign(place, rvalue));
    }

    pub(super) fn push_assign_constant(
        &mut self,
        block: BasicBlock,
        source_info: SourceInfo,
        place: Place,
        constant: Constant,
    ) {
        let rvalue = Rvalue::Use(Operand::Constant(Box::new(constant)), WithRetag::Yes);
        self.push_assign(block, source_info, place, rvalue);
    }

    /// `place = ()`.
    pub(super) fn push_assign_unit(
        &mut self,
        block: BasicBlock,
        source_info: SourceInfo,
        place: Place,
        unit: bluing_ty::ty::Ty,
    ) {
        let constant = Constant {
            ty: unit,
            value: ConstantValue::ZeroSized,
        };
        self.push_assign_constant(block, source_info, place, constant);
    }

    pub(super) fn push_fake_read(
        &mut self,
        block: BasicBlock,
        source_info: SourceInfo,
        cause: FakeReadCause,
        place: Place,
    ) {
        self.push(block, source_info, StatementKind::FakeRead(cause, place));
    }

    pub(super) fn push_place_mention(
        &mut self,
        block: BasicBlock,
        source_info: SourceInfo,
        place: Place,
    ) {
        self.push(block, source_info, StatementKind::PlaceMention(place));
    }

    pub(super) fn terminate(
        &mut self,
        block: BasicBlock,
        source_info: SourceInfo,
        kind: TerminatorKind,
    ) {
        let data = self.block_data_mut(block);
        debug_assert!(
            data.terminator.is_none(),
            "block {block:?} is terminated already"
        );
        data.terminator = Some(Terminator { source_info, kind });
    }

    pub(super) fn goto(&mut self, origin: BasicBlock, source_info: SourceInfo, target: BasicBlock) {
        self.terminate(origin, source_info, TerminatorKind::Goto { target });
    }
}
