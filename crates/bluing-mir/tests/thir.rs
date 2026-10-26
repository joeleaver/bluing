//! Checks THIR: adjustments, calls and desugarings made explicit, as rustc
//! makes them.

mod support;

use support::thir_of;

fn check(text: &str, expected: &str) {
    assert_eq!(thir_of(text, "f", false).trim_end(), expected.trim());
}

#[test]
fn method_receivers_are_borrowed_and_references_reborrowed() {
    check(
        "pub struct C(u8);
         impl C { pub fn bump(&mut self, by: u8) { self.0 += by; } }
         pub fn f(c: &mut C, x: &mut u8) { let mut d = C(1); d.bump(*x); c.bump(2); }",
        "
Block: ()
  Let
    PatBinding 2 Move: C
    Adt fields [0]: C
      Literal Int { value: 1, suffix: None }: u8
  Stmt
    Call: ()
      ZstLiteral: fn item `bump`
      Borrow Mut { two_phase: true }: &mut C
        VarRef 2: C
      Deref: u8
        VarRef 1: &mut u8
  Stmt
    Call: ()
      ZstLiteral: fn item `bump`
      Borrow Mut { two_phase: true }: &mut C
        Deref: C
          VarRef 0: &mut C
      Literal Int { value: 2, suffix: None }: u8",
    );
}

#[test]
fn deref_coercions_call_deref_on_the_tail() {
    check(
        "pub struct B(u8);
         impl std::ops::Deref for B { type Target = u8; fn deref(&self) -> &u8 { &self.0 } }
         pub fn f(b: &B) -> &u8 { b }",
        "
Block: &u8
  Borrow Shared: &u8
    Deref: u8
      Call: &u8
        ZstLiteral: fn item `deref`
        Borrow Shared: &B
          Deref: B
            VarRef 0: &B",
    );
}

#[test]
fn struct_updates_unsizing_operators_and_negative_literals() {
    check(
        "pub struct P { pub a: u8, pub b: u8 }
         #[derive(Clone, Copy)] pub struct V(u8);
         impl std::ops::Add for V { type Output = V; fn add(self, o: V) -> V { o } }
         pub fn f(p: P, v: V) -> P {
             let q = P { a: 1, ..p };
             let r: &[u8] = &[1, 2];
             let _ = v + v;
             let _ = -1i8;
             q
         }",
        "
Block: P
  Let
    PatBinding 2 Move: P
    Adt fields [0]: P
      Literal Int { value: 1, suffix: None }: u8
      VarRef 0: P
  Let
    PatBinding 3 Move: &[u8]
    PointerCoercion Unsize: &[u8]
      Borrow Shared: &[u8; 2]
        Deref: [u8; 2]
          Borrow Shared: &[u8; 2]
            Array: [u8; 2]
              Literal Int { value: 1, suffix: None }: u8
              Literal Int { value: 2, suffix: None }: u8
  Let
    PatWild: V
    Call: V
      ZstLiteral: fn item `add`
      VarRef 1: V
      VarRef 1: V
  Let
    PatWild: i8
    Literal -Int { value: 1, suffix: Some(I8) }: i8
  VarRef 2: P",
    );
}

#[test]
fn while_loops_statics_and_diverging_branches() {
    check(
        "pub static S: u8 = 1;
         pub fn f(c: bool) -> u8 { while c { break; } let y = if c { return 2 } else { S }; y }",
        "
Block: u8
  Stmt
    Loop: ()
      Block: ()
        If: ()
          Use: bool
            VarRef 0: bool
          NeverToAny: ()
            Block: !
              Stmt
                Break: !
          NeverToAny: ()
            Block: !
              Stmt
                Break: !
  Let
    PatBinding 1 Move: u8
    If: u8
      Use: bool
        VarRef 0: bool
      Block: u8
        NeverToAny: u8
          Return: !
            Literal Int { value: 2, suffix: None }: u8
      Block: u8
        Deref: u8
          StaticRef: &'static u8
  VarRef 1: u8",
    );
}

#[test]
fn default_binding_modes_dereference_in_the_pattern() {
    check(
        "pub enum E { A(u8), B }
         pub fn f(e: &E) -> u8 { match e { E::A(x) => *x, E::B => 0 } }",
        "
Block: u8
  Match: u8
    VarRef 0: &E
    Arm
      PatDeref: &E
        PatVariant: E
          field 0
            PatBinding 1 Ref(Not): u8
      Deref: u8
        VarRef 1: &u8
    Arm
      PatDeref: &E
        PatVariant: E
      Literal Int { value: 0, suffix: None }: u8",
    );
}

#[test]
fn expressions_are_wrapped_in_their_scopes() {
    let printed = thir_of(
        "fn t() -> u8 { 1 } pub fn f(c: bool) { if c { t(); } }",
        "f",
        true,
    );
    let expected = "
Scope Destruction
  Scope Node
    Block: ()
      Scope Destruction
        Scope Node
          If: ()
            Scope Destruction
              Scope Node
                Use: bool
                  Scope Node
                    VarRef 0: bool
            Scope Destruction
              Scope Node
                Block: ()
                  Stmt
                    Scope Node
                      Call: u8
                        Scope Node
                          ZstLiteral: fn item `t`";
    assert_eq!(printed.trim_end(), expected.trim());
}
