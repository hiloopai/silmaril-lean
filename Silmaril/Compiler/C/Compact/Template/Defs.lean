module

public import Silmaril.Compiler.C.Compact.Flow.Defs

/-! Checked holes for the append-only compact signed-int dialect. -/

@[expose] public section
namespace Silmaril.Compiler.C.Compact.Template

open Silmaril.Compile.C.Sem

structure ExprId where
  index : Nat
  deriving DecidableEq, Repr

structure StmtId where
  index : Nat
  deriving DecidableEq, Repr

inductive ExprType where
  | i32
  deriving DecidableEq, Repr

/-- An expression reads a prefix of the current slots. A statement reads a
prefix and preserves the entire store on fallthrough or return. -/
inductive Contract where
  | expr (result : ExprType) (slots : Nat)
  | stmt (slots : Nat)
  deriving DecidableEq, Repr

inductive Expr where
  | fixed (expr : Compact.Expr)
  | hole (id : ExprId)
  | bin (op : Op) (left right : Expr)
  deriving DecidableEq, Repr

inductive Stmt where
  | skip
  | ret (expr : Expr)
  | branch (test : Expr) (yes no : Stmt)
  | seq (first rest : Stmt)
  | hole (id : StmtId)
  deriving DecidableEq, Repr

structure Program where
  arity : Nat
  contracts : List Contract
  locals : List Expr
  code : Stmt
  deriving DecidableEq, Repr

inductive Fill where
  | expr (result : ExprType) (slots : Nat) (term : Compact.Expr)
  | stmt (slots : Nat) (code : Flow.Stmt Unit Compact.Expr)

-- Position is the key in the contract table. Each position has exactly one kind.
abbrev Filling := List Fill

def Fill.contract : Fill → Contract
  | .expr result slots _ => .expr result slots
  | .stmt slots _ => .stmt slots

/-- Statement fills cannot introduce slots. Both arms are checked, including
unreachable code. A return is permitted and propagates through sequence. -/
def stmtScoped (slots : Nat) : Flow.Stmt Unit Compact.Expr → Bool
  | .skip => true
  | .ret expr => expr.scoped slots
  | .branch test yes no => test.scoped slots && stmtScoped slots yes && stmtScoped slots no
  | .seq first rest => stmtScoped slots first && stmtScoped slots rest
  | .declare _ => false

def Fill.scoped : Fill → Bool
  | .expr .i32 slots term => term.scoped slots
  | .stmt slots code => stmtScoped slots code

def Expr.check (contracts : List Contract) (slots : Nat) : Expr → Except String Unit
  | .fixed expr => unless expr.scoped slots do throw "fixed expression outside signed-int scope"
  | .hole id => do
    match contracts[id.index]? with
    | some (.expr .i32 context) =>
      unless context ≤ slots do throw "expression hole context exceeds visible slots"
    | some (.stmt _) => throw "expression hole has a statement contract"
    | none => throw "undeclared expression hole"
  | .bin _ left right => left.check contracts slots *> right.check contracts slots

def Stmt.check (contracts : List Contract) (slots : Nat) : Stmt → Except String Unit
  | .skip => pure ()
  | .ret expr => expr.check contracts slots
  | .branch test yes no => test.check contracts slots *> yes.check contracts slots *> no.check contracts slots
  | .seq first rest => first.check contracts slots *> rest.check contracts slots
  | .hole id => do
    match contracts[id.index]? with
    | some (.stmt context) =>
      unless context ≤ slots do throw "statement hole context exceeds visible slots"
    | some (.expr ..) => throw "statement hole has an expression contract"
    | none => throw "undeclared statement hole"

def Program.check (program : Program) : Except String Unit := do
  for (init, index) in program.locals.zipIdx do
    init.check program.contracts (program.arity + index)
  program.code.check program.contracts (program.arity + program.locals.length)

def Filling.check : List Contract → Filling → Except String Unit
  | [], [] => pure ()
  | _ :: _, [] => throw "missing filling"
  | [], _ :: _ => throw "extra filling"
  | expected :: contracts, fill :: rest => do
    match expected, fill.contract with
    | .expr result slots, .expr result' slots' =>
      unless result == result' && slots == slots' do throw "expression filling type or context mismatch"
    | .stmt slots, .stmt slots' =>
      unless slots == slots' do throw "statement filling context mismatch"
    | _, _ => throw "wrong filling kind"
    unless fill.scoped do throw "filling outside signed-int scope or introduces a declaration"
    check contracts rest

/-- Total projections for structural lowering. After both checks succeed,
each referenced ID has a filling of its declared kind, so the defaults are unreachable. -/
def Filling.expr (filling : Filling) (id : ExprId) : Compact.Expr :=
  match filling[id.index]? with
  | some (.expr _ _ term) => term
  | _ => .literal 0

def Filling.stmt (filling : Filling) (id : StmtId) : Flow.Stmt Unit Compact.Expr :=
  match filling[id.index]? with
  | some (.stmt _ code) => code
  | _ => .skip

def Expr.lower (filling : Filling) : Expr → Compact.Expr
  | .fixed expr => expr
  | .hole id => Filling.expr filling id
  | .bin op left right => .bin op (left.lower filling) (right.lower filling)

def Stmt.lower (filling : Filling) : Stmt → Flow.Stmt Unit Compact.Expr
  | .skip => .skip
  | .ret expr => .ret (expr.lower filling)
  | .branch test yes no => .branch (test.lower filling) (yes.lower filling) (no.lower filling)
  | .seq first rest => .seq (first.lower filling) (rest.lower filling)
  | .hole id => Filling.stmt filling id

def Program.lower (program : Program) (filling : Filling) : Flow.Body Unit Compact.Expr :=
  ⟨program.locals.map (fun init => ((), init.lower filling)), program.code.lower filling⟩

/-- Static checks establish the signed-int dialect, hole kinds and slot scopes.
Execution can still stop, for example on signed overflow. -/
def Program.instantiate (program : Program) (filling : Filling) :
    Except String (Flow.Body Unit Compact.Expr) := do
  program.check
  Filling.check program.contracts filling
  return program.lower filling

abbrev Entry := Array Int
abbrev Stop := C0.Stop

def Program.admitsEntry (program : Program) (entry : Entry) : Bool :=
  entry.size == program.arity && entry.toList.all (C0.inRange 4 true)

abbrev EvalAgrees (state : Entry → Entry → Prop) (left right : Compact.Expr) : Prop :=
  Flow.Step.Agrees state Eq Eq (flowSemantics.eval left) (flowSemantics.eval right)

abbrev CodeAgrees (state : Entry → Entry → Prop) (left right : Flow.Stmt Unit Compact.Expr) : Prop :=
  Flow.Step.Agrees state Eq (Flow.Control.Rel Eq) (left.run flowSemantics) (right.run flowSemantics)

/-- A local agreement obligation for each fixed term and expression hole.
Operators compose these obligations in the compact evaluator's order. -/
def Expr.Agrees (state : Entry → Entry → Prop) (left right : Filling) : Expr → Prop
  | .fixed expr => EvalAgrees state expr expr
  | .hole id => EvalAgrees state (Filling.expr left id) (Filling.expr right id)
  | .bin _ lhs rhs => lhs.Agrees state left right ∧ rhs.Agrees state left right

def Stmt.Agrees (state : Entry → Entry → Prop) (left right : Filling) : Stmt → Prop
  | .skip => True
  | .ret expr => expr.Agrees state left right
  | .branch test yes no => test.Agrees state left right ∧ yes.Agrees state left right ∧ no.Agrees state left right
  | .seq first rest => first.Agrees state left right ∧ rest.Agrees state left right
  | .hole id => CodeAgrees state (Filling.stmt left id) (Filling.stmt right id)

def Program.Agrees (state : Entry → Entry → Prop) (program : Program) (left right : Filling) : Prop :=
  (∀ init ∈ program.locals, init.Agrees state left right) ∧ program.code.Agrees state left right

/-- Initialize a local with two uses of expression hole 0, run statement
hole 1, then return the local on fallthrough. -/
def doubling : Program :=
  ⟨1, [.expr .i32 1, .stmt 2], [.bin .add (.hole ⟨0⟩) (.hole ⟨0⟩)],
    .seq (.hole ⟨1⟩) (.ret (.fixed (.slot 1)))⟩

end Silmaril.Compiler.C.Compact.Template
