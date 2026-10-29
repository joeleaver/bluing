//! A readable form of MIR, for tests, in the format of rustc's MIR dumps
//! (`-Zdump-mir=built`), so the two can be compared line by line.

mod constant;
mod path;

use std::fmt::Write;

use bluing_hir::body::BodyOwner;
use bluing_hir::hir::Fields;
use bluing_ty::TyCx;
use bluing_ty::generics::Generics;
use bluing_ty::ty::{AdtId, CallableId, Const, Mutability, Substs, Ty};

use super::{
    AggregateKind, AssertKind, BasicBlock, BinOp, Body, BorrowKind, FakeBorrowKind, MirOwner,
    OUTERMOST_SOURCE_SCOPE, Operand, Place, PlaceElem, RawPtrKind, Rvalue, SourceScope,
    StatementKind, TerminatorKind, UnwindAction, WithRetag,
};

/// Prints `body`, naming generic parameters from `generics`.
pub fn print_body(body: &Body, cx: &mut TyCx<'_>, generics: Option<&Generics>) -> String {
    let mut printer = Printer {
        cx,
        generics,
        body,
        out: String::new(),
    };
    printer.body();
    printer.out
}

struct Printer<'p, 'cx> {
    cx: &'p mut TyCx<'cx>,
    generics: Option<&'p Generics>,
    body: &'p Body,
    out: String,
}

impl Printer<'_, '_> {
    fn ty(&self, ty: Ty) -> String {
        self.cx.display(ty, self.generics)
    }

    fn body(&mut self) {
        let body = self.body;
        let hir = self.cx.hir;
        let ret = self.ty(body.return_ty());
        let args: Vec<String> = (1..=body.arg_count)
            .map(|index| format!("_{index}: {}", self.ty(body.local_decls[index].ty)))
            .collect();
        let args = args.join(", ");
        let owner = match body.owner {
            // rustc names a promoted constant after its owner's path.
            owner if let Some(promoted) = body.promoted => {
                let name = crate::check_consts::owner_name(self.cx, owner.body());
                self.line(
                    0,
                    &format!("const {name}::promoted[{}]: {ret} = {{", promoted.0),
                );
                return self.rest();
            }
            MirOwner::Ctor(callable) => {
                let name = match callable {
                    CallableId::StructCtor(id) => hir.structs[id].name.to_string(),
                    CallableId::VariantCtor(id) => {
                        let variant = &hir.variants[id];
                        format!("{}::{}", hir.enums[variant.parent].name, variant.name)
                    }
                    CallableId::Fn(_) => unreachable!("a function is no constructor"),
                };
                self.line(0, &format!("fn {name}({args}) -> {ret} {{"));
                return self.rest();
            }
            MirOwner::Body(owner) => owner,
        };
        let head = match owner {
            BodyOwner::Fn(id) => format!("fn {}({args}) -> {ret} {{", hir.functions[id].name),
            BodyOwner::Const(id) => {
                let name = hir.consts[id]
                    .name
                    .as_ref()
                    .map_or("_".to_owned(), |name| name.to_string());
                format!("const {name}: {ret} = {{")
            }
            BodyOwner::Static(id) => {
                let s = &hir.statics[id];
                let mutability = if s.is_mut { "mut " } else { "" };
                format!("static {mutability}{}: {ret} = {{", s.name)
            }
            // rustc prints an anonymous constant without `const`.
            BodyOwner::AnonConst(_) => {
                let name = crate::check_consts::owner_name(self.cx, owner);
                format!("{name}: {ret} = {{")
            }
        };
        self.line(0, &head);
        self.rest();
    }

    /// The body after its head: its scopes, blocks and closing brace.
    fn rest(&mut self) {
        let body = self.body;
        self.scope_tree(OUTERMOST_SOURCE_SCOPE, 1);
        for (index, block) in body.basic_blocks.iter().enumerate() {
            self.out.push('\n');
            let cleanup = if block.is_cleanup { " (cleanup)" } else { "" };
            self.line(1, &format!("bb{index}{cleanup}: {{"));
            for statement in &block.statements {
                let text = self.statement(&statement.kind);
                self.line(2, &format!("{text};"));
            }
            let terminator = match &block.terminator {
                Some(terminator) => self.terminator(&terminator.kind),
                None => "<no terminator>".to_owned(),
            };
            self.line(2, &format!("{terminator};"));
            self.line(1, "}");
        }
        self.line(0, "}");
    }

    /// The variables and locals of `scope`, then its child scopes, as
    /// rustc's MIR dumps print them.
    fn scope_tree(&mut self, scope: SourceScope, depth: usize) {
        let body = self.body;
        for info in &body.var_debug_info {
            if info.source_info.scope == scope {
                self.line(depth, &format!("debug {} => _{};", info.name, info.local.0));
            }
        }
        for (index, decl) in body.local_decls.iter().enumerate() {
            if (1..=body.arg_count).contains(&index) || decl.source_info.scope != scope {
                continue;
            }
            let mutability = match decl.mutability {
                Mutability::Mut => "mut ",
                Mutability::Not => "",
            };
            let line = format!("let {mutability}_{index}: {};", self.ty(decl.ty));
            self.line(depth, &line);
        }
        for (index, data) in body.source_scopes.iter().enumerate() {
            if data.parent == Some(scope) {
                self.line(depth, &format!("scope {index} {{"));
                self.scope_tree(SourceScope(index as u32), depth + 1);
                self.line(depth, "}");
            }
        }
    }

    fn line(&mut self, depth: usize, text: &str) {
        let _ = writeln!(self.out, "{}{text}", "    ".repeat(depth));
    }

    fn statement(&mut self, kind: &StatementKind) -> String {
        match kind {
            StatementKind::Assign(place, rvalue) => {
                format!("{} = {}", self.place(place), self.rvalue(rvalue))
            }
            StatementKind::FakeRead(cause, place) => {
                let cause = match cause {
                    super::FakeReadCause::ForMatchedPlace => "ForMatchedPlace(None)".to_owned(),
                    super::FakeReadCause::ForLet => "ForLet(None)".to_owned(),
                    other => format!("{other:?}"),
                };
                format!("FakeRead({cause}, {})", self.place(place))
            }
            StatementKind::StorageLive(local) => format!("StorageLive(_{})", local.0),
            StatementKind::StorageDead(local) => format!("StorageDead(_{})", local.0),
            StatementKind::PlaceMention(place) => format!("PlaceMention({})", self.place(place)),
            StatementKind::Nop => "nop".to_owned(),
        }
    }

    fn terminator(&mut self, kind: &TerminatorKind) -> String {
        let (head, labels, successors, unwind): (String, Vec<String>, Vec<BasicBlock>, _) =
            match kind {
                TerminatorKind::Goto { target } => {
                    ("goto".into(), vec![String::new()], vec![*target], None)
                }
                TerminatorKind::SwitchInt { discr, targets } => {
                    let mut labels: Vec<String> =
                        targets.values.iter().map(|(v, _)| v.to_string()).collect();
                    labels.push("otherwise".into());
                    let mut successors: Vec<BasicBlock> =
                        targets.values.iter().map(|(_, b)| *b).collect();
                    successors.push(targets.otherwise);
                    let head = format!("switchInt({})", self.operand(discr));
                    (head, labels, successors, None)
                }
                TerminatorKind::UnwindResume => ("resume".into(), vec![], vec![], None),
                TerminatorKind::Return => ("return".into(), vec![], vec![], None),
                TerminatorKind::Unreachable => ("unreachable".into(), vec![], vec![], None),
                TerminatorKind::Drop {
                    place,
                    target,
                    unwind,
                    ..
                } => {
                    let head = format!("drop({})", self.place(place));
                    (head, vec!["return".into()], vec![*target], Some(*unwind))
                }
                TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target,
                    unwind,
                    ..
                } => {
                    let args: Vec<String> =
                        args.iter().map(|arg| self.operand(&arg.node)).collect();
                    let head = format!(
                        "{} = {}({})",
                        self.place(destination),
                        self.operand(func),
                        args.join(", ")
                    );
                    let (labels, successors) = match target {
                        Some(target) => (vec!["return".to_owned()], vec![*target]),
                        None => (vec![], vec![]),
                    };
                    (head, labels, successors, Some(*unwind))
                }
                TerminatorKind::Assert {
                    cond,
                    expected,
                    msg,
                    target,
                    unwind,
                } => {
                    let not = if *expected { "" } else { "!" };
                    let head = format!(
                        "assert({not}{}, {})",
                        self.operand(cond),
                        self.assert_message(msg)
                    );
                    (head, vec!["success".into()], vec![*target], Some(*unwind))
                }
                TerminatorKind::FalseEdge {
                    real_target,
                    imaginary_target,
                } => (
                    "falseEdge".into(),
                    vec!["real".into(), "imaginary".into()],
                    vec![*real_target, *imaginary_target],
                    None,
                ),
                TerminatorKind::FalseUnwind {
                    real_target,
                    unwind,
                } => (
                    "falseUnwind".into(),
                    vec!["real".into()],
                    vec![*real_target],
                    Some(*unwind),
                ),
            };
        successor_labels(head, labels, successors, unwind)
    }

    fn assert_message(&mut self, msg: &AssertKind) -> String {
        match msg {
            AssertKind::BoundsCheck { len, index } => format!(
                "\"index out of bounds: the length is {{}} but the index is {{}}\", {}, {}",
                self.operand(len),
                self.operand(index)
            ),
            AssertKind::OverflowNeg(op) => format!(
                "\"attempt to negate `{{}}`, which would overflow\", {}",
                self.operand(op)
            ),
            AssertKind::DivisionByZero(op) => {
                format!("\"attempt to divide `{{}}` by zero\", {}", self.operand(op))
            }
            AssertKind::RemainderByZero(op) => format!(
                "\"attempt to calculate the remainder of `{{}}` with a divisor of zero\", {}",
                self.operand(op)
            ),
            AssertKind::Overflow(op, l, r) => {
                let (l, r) = (self.operand(l), self.operand(r));
                match op {
                    BinOp::Add => {
                        format!(
                            "\"attempt to compute `{{}} + {{}}`, which would overflow\", {l}, {r}"
                        )
                    }
                    BinOp::Sub => {
                        format!(
                            "\"attempt to compute `{{}} - {{}}`, which would overflow\", {l}, {r}"
                        )
                    }
                    BinOp::Mul => {
                        format!(
                            "\"attempt to compute `{{}} * {{}}`, which would overflow\", {l}, {r}"
                        )
                    }
                    BinOp::Div => {
                        format!(
                            "\"attempt to compute `{{}} / {{}}`, which would overflow\", {l}, {r}"
                        )
                    }
                    BinOp::Rem => format!(
                        "\"attempt to compute the remainder of `{{}} % {{}}`, which would overflow\", {l}, {r}"
                    ),
                    BinOp::Shr => {
                        format!("\"attempt to shift right by `{{}}`, which would overflow\", {r}")
                    }
                    BinOp::Shl => {
                        format!("\"attempt to shift left by `{{}}`, which would overflow\", {r}")
                    }
                    other => unreachable!("{other:?} cannot overflow"),
                }
            }
        }
    }

    fn place(&self, place: &Place) -> String {
        let mut out = String::new();
        for elem in place.projection.iter().rev() {
            match elem {
                PlaceElem::Downcast(_) | PlaceElem::Field(..) => out.push('('),
                PlaceElem::Deref => out.push_str("(*"),
                _ => {}
            }
        }
        let _ = write!(out, "_{}", place.local.0);
        for elem in &place.projection {
            let _ = match elem {
                PlaceElem::Downcast(variant) => {
                    write!(out, " as {})", self.cx.hir.variants[*variant].name)
                }
                PlaceElem::Deref => write!(out, ")"),
                PlaceElem::Field(index, ty) => write!(out, ".{index}: {})", self.ty(*ty)),
                PlaceElem::Index(local) => write!(out, "[_{}]", local.0),
                PlaceElem::ConstantIndex {
                    offset,
                    min_length,
                    from_end: false,
                } => write!(out, "[{offset} of {min_length}]"),
                PlaceElem::ConstantIndex {
                    offset,
                    min_length,
                    from_end: true,
                } => write!(out, "[-{offset} of {min_length}]"),
                PlaceElem::Subslice {
                    from,
                    to,
                    from_end: true,
                } if *to == 0 => write!(out, "[{from}:]"),
                PlaceElem::Subslice {
                    from,
                    to: 0,
                    from_end: false,
                } => write!(out, "[{from}:]"),
                PlaceElem::Subslice {
                    from,
                    to,
                    from_end: true,
                } => write!(out, "[{from}:-{to}]"),
                PlaceElem::Subslice {
                    from,
                    to,
                    from_end: false,
                } => write!(out, "[{from}..{to}]"),
            };
        }
        out
    }

    fn operand(&mut self, operand: &Operand) -> String {
        match operand {
            Operand::Copy(place) => format!("copy {}", self.place(place)),
            Operand::Move(place) => format!("move {}", self.place(place)),
            Operand::Constant(constant) => self.constant(constant),
        }
    }

    fn rvalue(&mut self, rvalue: &Rvalue) -> String {
        match rvalue {
            Rvalue::Use(operand, WithRetag::Yes) => self.operand(operand),
            Rvalue::Use(operand, WithRetag::No) => format!("no_retag {}", self.operand(operand)),
            Rvalue::CopyForDeref(place) => format!("deref_copy {}", self.place(place)),
            Rvalue::Repeat(operand, count) => {
                let count = match count {
                    Const::Value(value) => value.to_string(),
                    Const::Param(index) => self
                        .generics
                        .and_then(|g| g.name(*index))
                        .map_or_else(|| format!("#{}", index.0), |name| name.to_string()),
                    other => format!("{other:?}"),
                };
                format!("[{}; {count}]", self.operand(operand))
            }
            Rvalue::Ref(kind, place) => {
                let kind = match kind {
                    BorrowKind::Shared => "",
                    BorrowKind::Fake(FakeBorrowKind::Deep) => "fake ",
                    BorrowKind::Fake(FakeBorrowKind::Shallow) => "fake shallow ",
                    BorrowKind::Mut { .. } => "mut ",
                };
                format!("&{kind}{}", self.place(place))
            }
            Rvalue::RawPtr(kind, place) => {
                let kind = match kind {
                    RawPtrKind::Const => "const",
                    RawPtrKind::Mut => "mut",
                    RawPtrKind::FakeForPtrMetadata => "const (fake)",
                };
                format!("&raw {kind} {}", self.place(place))
            }
            Rvalue::Cast(kind, operand, ty) => {
                format!("{} as {} ({kind:?})", self.operand(operand), self.ty(*ty))
            }
            Rvalue::BinaryOp(op, operands) => {
                let (a, b) = (self.operand(&operands.0), self.operand(&operands.1));
                format!("{op:?}({a}, {b})")
            }
            Rvalue::UnaryOp(op, operand) => format!("{op:?}({})", self.operand(operand)),
            Rvalue::Discriminant(place) => format!("discriminant({})", self.place(place)),
            Rvalue::Aggregate(kind, operands) => {
                let operands: Vec<String> = operands.iter().map(|op| self.operand(op)).collect();
                match &**kind {
                    AggregateKind::Array(_) => format!("[{}]", operands.join(", ")),
                    AggregateKind::Tuple if operands.is_empty() => "()".to_owned(),
                    AggregateKind::Tuple if operands.len() == 1 => format!("({},)", operands[0]),
                    AggregateKind::Tuple => format!("({})", operands.join(", ")),
                    AggregateKind::Adt {
                        adt,
                        variant,
                        substs,
                    } => self.adt_aggregate(*adt, *variant, *substs, &operands),
                }
            }
        }
    }

    fn adt_aggregate(
        &self,
        adt: AdtId,
        variant: Option<bluing_hir::VariantId>,
        substs: Substs,
        operands: &[String],
    ) -> String {
        let hir = self.cx.hir;
        let args = self.args(substs, 0);
        let (name, fields) = match (adt, variant) {
            (AdtId::Struct(id), _) => (
                format!("{}{args}", hir.structs[id].name),
                &hir.structs[id].fields,
            ),
            (AdtId::Enum(id), Some(variant)) => (
                format!(
                    "{}{args}::{}",
                    hir.enums[id].name, hir.variants[variant].name
                ),
                &hir.variants[variant].fields,
            ),
            (AdtId::Enum(_), None) => unreachable!("an enum aggregate names its variant"),
        };
        // rustc formats them as `Debug` does: without fields, the name.
        match fields {
            Fields::Unit => name,
            _ if operands.is_empty() => name,
            Fields::Tuple(_) => format!("{name}({})", operands.join(", ")),
            Fields::Record(fields) => {
                let fields: Vec<String> = fields
                    .iter()
                    .zip(operands)
                    .map(|(field, operand)| format!("{}: {operand}", field.name))
                    .collect();
                format!("{name} {{ {} }}", fields.join(", "))
            }
        }
    }
}

/// A terminator's head with its successors, as rustc prints them.
fn successor_labels(
    head: String,
    labels: Vec<String>,
    mut successors: Vec<BasicBlock>,
    unwind: Option<UnwindAction>,
) -> String {
    let mut labels = labels;
    if let Some(UnwindAction::Cleanup(block)) = unwind {
        labels.push("unwind".into());
        successors.push(block);
    }
    let shown_unwind = match unwind {
        None | Some(UnwindAction::Cleanup(_)) => None,
        Some(UnwindAction::Continue) => Some("unwind continue"),
        Some(UnwindAction::Unreachable) => Some("unwind unreachable"),
        Some(UnwindAction::Terminate) => Some("unwind terminate(cleanup)"),
    };
    match (successors.len(), shown_unwind) {
        (0, None) => head,
        (0, Some(unwind)) => format!("{head} -> {unwind}"),
        (1, None) => format!("{head} -> bb{}", successors[0].0),
        _ => {
            let mut parts: Vec<String> = labels
                .iter()
                .zip(&successors)
                .map(|(label, block)| format!("{label}: bb{}", block.0))
                .collect();
            parts.extend(shown_unwind.map(str::to_owned));
            format!("{head} -> [{}]", parts.join(", "))
        }
    }
}
