module

public import Silmaril.Wasm.Wax.Full.Compile.Lower.Check.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Check.Thms

/-! # Differential checks of `Check.constant`

`baseline` is a test-only copy of the checker as it was before the structural refactor: a
`partial` definition with a local `go` and `for` loops over struct fields and fixed-array
elements. It is `meta`, so it is not a second production path. Each `#guard` runs both on one
sample and pins the expected outcome, so first-error order is checked as well as agreement.
These are executable samples, not a Lean equivalence theorem.

The samples cover every branch of the checker:
* the leaves `null`, `structDefault`, `int`, `float`, `char` and `string`;
* `get` of an immutable global, a mutable global, and a non-global;
* the recursive branches `arrayDefault`, `struct` (value fields and shorthand reads),
  `arrayFixed`, `array`, `contNew`, a reference `cast` and `+`, with an error in the first and in
  the second operand or element;
* the typing test of `+` (an `i32` node, an untyped node) and a non-arithmetic operator;
* `-` on an integer and a float literal, `-` and `!` on other operands, and unary `+`;
* `call` of `v128::…` and of another path, `path` with namespace `<func>` and another;
* the fallback (`nop`). -/

namespace Silmaril.Wasm.Wax.Full.Lower.Check.ConstantTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- The checker before the refactor (test-only). -/
meta partial def baseline (t : Typing) (globals : List (String × Bool)) (i : TypedInstr) :
    Except String Unit := do
  let required : Except String Unit := .error "Only constant expressions are allowed here."
  let rec go (i : TypedInstr) : Except String Unit := do
    match i.desc with
    | .get x =>
      match globals.lookup x.desc with
      | some true => .error "A constant expression may only read an immutable global."
      | _ => pure ()
    | .null | .structDefault _ | .int _ | .float _ | .char _ | .string .. => pure ()
    | .arrayDefault _ len => go len
    | .struct _ fs => for (n, v) in fs do
        match v with
        | some v => go v
        | none => match globals.lookup n.desc with
          | some true => .error "A constant expression may only read an immutable global."
          | _ => pure ()
    | .arrayFixed _ es => for e in es do go e
    | .array _ a b => do go a; go b
    | .contNew _ f => go f
    | .binOp op a b =>
      match op.desc with
      | .add | .sub | .mul => do
        go a; go b
        match t.valType? i with
        | some .i32 | some .i64 => pure ()
        | _ => required
      | _ => required
    | .cast v (.valtype (.ref _)) => go v
    | .unOp op v =>
      match op.desc, v.desc with
      | .pos, _ => go v
      | .neg, .int _ | .neg, .float _ => pure ()
      | _, _ => required
    | .call ⟨.path ns _, _, _⟩ _ => if ns.desc == "v128" then pure () else required
    | .path ns _ => if ns.desc == "<func>" then pure () else required
    | _ => required
  go i

meta def outcome : Except String Unit → String
  | .ok () => "ok"
  | .error e => e

meta def an : Annot := ⟨#[], Loc.dummy⟩
/-- An annotation on cell `0`, which `T` types `i32`. -/
meta def an0 : Annot := ⟨#[0], Loc.dummy⟩
meta def mk (d : InstrDesc Annot) : TypedInstr := .mk d an {}
meta def idn (s : String) : Ident := ⟨s, Loc.dummy⟩
meta def T : Typing := ⟨{ nodes := #[.root (.valtype ⟨.i32, none⟩)] }, {}⟩
/-- `g` immutable, `m` mutable; any other name is not a global. -/
meta def gl : List (String × Bool) := [("g", false), ("m", true)]

meta def ok' := "ok"
meta def req := "Only constant expressions are allowed here."
meta def mutErr := "A constant expression may only read an immutable global."

/-- Both checkers agree on `i` and return `expected`. -/
meta def agrees (i : TypedInstr) (expected : String) : Bool :=
  outcome (constant T gl i) == expected && outcome (baseline T gl i) == expected

meta def lit := mk (.int "1")
meta def bad := mk .nop
meta def mread := mk (.get (idn "m"))
meta def op (o : BinOp) : Located BinOp := ⟨o, Loc.dummy⟩
meta def uop (o : UnOp) : Located UnOp := ⟨o, Loc.dummy⟩

-- Leaves.
#guard agrees (mk .null) ok'
#guard agrees (mk (.structDefault none)) ok'
#guard agrees lit ok'
#guard agrees (mk (.float "2.5")) ok'
#guard agrees (mk (.char 'a')) ok'
#guard agrees (mk (.string none [104, 105])) ok'
-- Global reads.
#guard agrees (mk (.get (idn "g"))) ok'
#guard agrees mread mutErr
#guard agrees (mk (.get (idn "f"))) ok'
-- `arrayDefault`.
#guard agrees (mk (.arrayDefault none lit)) ok'
#guard agrees (mk (.arrayDefault none bad)) req
-- `struct`: value fields, shorthand reads, and the first error in field order.
#guard agrees (mk (.struct none [])) ok'
#guard agrees (mk (.struct none [(idn "x", some lit), (idn "g", none)])) ok'
#guard agrees (mk (.struct none [(idn "m", none)])) mutErr
#guard agrees (mk (.struct none [(idn "x", some bad), (idn "m", none)])) req
#guard agrees (mk (.struct none [(idn "m", none), (idn "x", some bad)])) mutErr
#guard agrees (mk (.struct none [(idn "x", some mread), (idn "y", some bad)])) mutErr
#guard agrees (mk (.struct none [(idn "x", some lit), (idn "y", some bad)])) req
-- `arrayFixed`: the first error in element order.
#guard agrees (mk (.arrayFixed none [])) ok'
#guard agrees (mk (.arrayFixed none [lit, mk (.float "1.0")])) ok'
#guard agrees (mk (.arrayFixed none [lit, bad, mread])) req
#guard agrees (mk (.arrayFixed none [lit, mread, bad])) mutErr
-- `array`: the first error between the two operands.
#guard agrees (mk (.array none lit lit)) ok'
#guard agrees (mk (.array none bad mread)) req
#guard agrees (mk (.array none mread bad)) mutErr
#guard agrees (mk (.array none lit bad)) req
-- `contNew`.
#guard agrees (mk (.contNew (idn "k") lit)) ok'
#guard agrees (mk (.contNew (idn "k") mread)) mutErr
-- `binOp`: operand order, then the node's type.
#guard agrees (.mk (.binOp (op .add) lit lit) an0 {}) ok'
#guard agrees (.mk (.binOp (op .mul) lit lit) an0 {}) ok'
#guard agrees (mk (.binOp (op .sub) lit lit)) req
#guard agrees (.mk (.binOp (op .add) bad mread) an0 {}) req
#guard agrees (.mk (.binOp (op .add) mread bad) an0 {}) mutErr
#guard agrees (.mk (.binOp (op .add) lit mread) an0 {}) mutErr
#guard agrees (.mk (.binOp (op (.div none)) lit lit) an0 {}) req
-- `cast`.
#guard agrees (mk (.cast lit (.valtype (.ref ⟨true, .any⟩)))) ok'
#guard agrees (mk (.cast mread (.valtype (.ref ⟨true, .any⟩)))) mutErr
#guard agrees (mk (.cast lit (.valtype .i32))) req
-- `unOp`.
#guard agrees (mk (.unOp (uop .neg) lit)) ok'
#guard agrees (mk (.unOp (uop .neg) (mk (.float "1.5")))) ok'
#guard agrees (mk (.unOp (uop .neg) (mk (.get (idn "g"))))) req
#guard agrees (mk (.unOp (uop .not) lit)) req
#guard agrees (mk (.unOp (uop .pos) lit)) ok'
#guard agrees (mk (.unOp (uop .pos) mread)) mutErr
-- `call` and `path`.
#guard agrees (mk (.call (mk (.path (idn "v128") (idn "const"))) [bad])) ok'
#guard agrees (mk (.call (mk (.path (idn "i32") (idn "x"))) [])) req
#guard agrees (mk (.call lit [])) req
#guard agrees (mk (.path (idn "<func>") (idn "f"))) ok'
#guard agrees (mk (.path (idn "a") (idn "f"))) req
-- The fallback.
#guard agrees bad req

end Silmaril.Wasm.Wax.Full.Lower.Check.ConstantTests
