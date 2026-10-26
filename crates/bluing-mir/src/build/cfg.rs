//! The control-flow graph being built.

use bluing_base::TextRange;

use crate::mir::{
    BasicBlock, BasicBlockData, Constant, ConstantValue, FakeReadCause, Operand, Place, Rvalue,
    Statement, StatementKind, Terminator, TerminatorKind,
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

    pub(super) fn push(&mut self, block: BasicBlock, range: TextRange, kind: StatementKind) {
        self.block_data_mut(block)
            .statements
            .push(Statement { range, kind });
    }

    pub(super) fn push_assign(
        &mut self,
        block: BasicBlock,
        range: TextRange,
        place: Place,
        rvalue: Rvalue,
    ) {
        self.push(block, range, StatementKind::Assign(place, rvalue));
    }

    pub(super) fn push_assign_constant(
        &mut self,
        block: BasicBlock,
        range: TextRange,
        place: Place,
        constant: Constant,
    ) {
        let rvalue = Rvalue::Use(Operand::Constant(Box::new(constant)));
        self.push_assign(block, range, place, rvalue);
    }

    /// `place = ()`.
    pub(super) fn push_assign_unit(
        &mut self,
        block: BasicBlock,
        range: TextRange,
        place: Place,
        unit: bluing_ty::ty::Ty,
    ) {
        let constant = Constant {
            ty: unit,
            value: ConstantValue::ZeroSized,
        };
        self.push_assign_constant(block, range, place, constant);
    }

    pub(super) fn push_fake_read(
        &mut self,
        block: BasicBlock,
        range: TextRange,
        cause: FakeReadCause,
        place: Place,
    ) {
        self.push(block, range, StatementKind::FakeRead(cause, place));
    }

    pub(super) fn push_place_mention(&mut self, block: BasicBlock, range: TextRange, place: Place) {
        self.push(block, range, StatementKind::PlaceMention(place));
    }

    pub(super) fn terminate(&mut self, block: BasicBlock, range: TextRange, kind: TerminatorKind) {
        let data = self.block_data_mut(block);
        debug_assert!(
            data.terminator.is_none(),
            "block {block:?} is terminated already"
        );
        data.terminator = Some(Terminator { range, kind });
    }

    pub(super) fn goto(&mut self, origin: BasicBlock, range: TextRange, target: BasicBlock) {
        self.terminate(origin, range, TerminatorKind::Goto { target });
    }
}
