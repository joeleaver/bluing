//! Checks that the MIR validator finds what is wrong in a body.

mod support;

use bluing_mir::mir::{
    Constant, ConstantValue, Operand, Rvalue, StatementKind, TerminatorKind, WithRetag, validate,
};

#[test]
fn mismatched_assignments_and_calls_are_found() {
    let text = "pub fn g(x: u8) -> u8 { x } pub fn f(x: u8) -> u8 { let y = x; g(y) }";
    support::with_mir(text, "f", |cx, queries, env, mir| {
        assert!(validate(mir, cx, queries, env).is_empty());
        let mut broken = mir.clone();
        // `y = x` with a `bool` instead.
        let bool_ty = cx.interner.bool();
        let assignment = broken.basic_blocks[0]
            .statements
            .iter_mut()
            .find_map(|statement| match &mut statement.kind {
                StatementKind::Assign(_, rvalue) => Some(rvalue),
                _ => None,
            })
            .expect("an assignment");
        *assignment = Rvalue::Use(
            Operand::Constant(Box::new(Constant {
                ty: bool_ty,
                value: ConstantValue::Scalar(1),
            })),
            WithRetag::Yes,
        );
        // The call without its argument.
        for block in &mut broken.basic_blocks {
            if let Some(terminator) = &mut block.terminator
                && let TerminatorKind::Call { args, .. } = &mut terminator.kind
            {
                args.clear();
            }
        }
        let problems = validate(&broken, cx, queries, env);
        assert_eq!(problems.len(), 2, "{problems:#?}");
        assert!(problems[0].contains("assignment of type `bool` where `u8` is expected"));
        assert!(problems[1].contains("a call with 0 arguments of a function taking 1"));
    });
}
