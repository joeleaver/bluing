//! The constants a body requires, as rustc's `RequiredConstsVisitor`
//! finds them before promotion: those used in blocks the body can reach
//! whose evaluation may fail. Evaluation evaluates them before the body
//! runs, so a failure in code that does not run is still seen.

use crate::mir::visit::Visitor;
use crate::mir::{Body, Constant, ConstantValue, Location};
use bluing_ty::ty::Const;

/// Whether evaluating `constant` may fail: not if it is a value already.
pub fn is_required(constant: &Constant) -> bool {
    match &constant.value {
        ConstantValue::Unevaluated { .. } | ConstantValue::Promoted { .. } => true,
        ConstantValue::Ty(value) => !matches!(value, Const::Value(_)),
        ConstantValue::Scalar(_)
        | ConstantValue::ZeroSized
        | ConstantValue::Str(_)
        | ConstantValue::ByteStr(_)
        | ConstantValue::StaticRef(_) => false,
    }
}

struct RequiredConsts(Vec<Constant>);

impl Visitor for RequiredConsts {
    fn visit_constant(&mut self, constant: &Constant, _: Location) {
        if is_required(constant) {
            self.0.push(constant.clone());
        }
    }
}

/// Sets the constants `body` requires.
pub fn compute_required_consts(body: &mut Body) {
    let mut visitor = RequiredConsts(Vec::new());
    for block in body.reverse_postorder() {
        visitor.visit_basic_block(block, body.block(block));
    }
    body.required_consts = visitor.0;
}
