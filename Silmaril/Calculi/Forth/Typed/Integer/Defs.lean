module

public import Silmaril.Calculi.Forth.Concrete.Defs
public import Silmaril.Calculi.Forth.Typed.Check.Defs
public import Silmaril.Calculi.Forth.Typed.Model

/-! # Typed entry points for the batch integer Forth compiler -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed.Integer

open Concrete (Prim Program)

inductive Kind where
  | num | flag
  deriving Repr, DecidableEq

def arithmetic : Prim → Option (Effect Kind)
  | .add | .mul | .sub => some ⟨[.num, .num], [.num]⟩
  | .eq | .lt => some ⟨[.num, .num], [.flag]⟩
  | .zeroEq => some ⟨[.num], [.flag]⟩
  | .stack _ | .div => none

/-- Flags denote canonical comparison results. The concrete branch
test accepts any integer. Arithmetic requires number sorts. -/
def spec : Spec Int Prim Kind where
  cell t a := match t with
    | .num => True
    | .flag => a = -1 ∨ a = 0
  lit _ := .num
  literal _ := trivial
  flag _ := True
  prim p e := (∃ op, p = .stack op ∧ op.apply e.input = .ok e.output) ∨ arithmetic p = some e

def arity : StackOp → Nat
  | .dup | .drop => 1
  | .rot => 3
  | _ => 2

def primitive (p : Prim) (i : Shape Kind) : Option (Σ o, PrimType spec p i o) :=
  match p with
  | .stack op =>
    let args := i.take (arity op)
    match h : op.apply args with
    | .error _ => none
    | .ok out => instantiate? ⟨args, out⟩ (Or.inl ⟨op, rfl, h⟩) i
  | p =>
    match h : arithmetic p with
    | none => none
    | some e => instantiate? e (Or.inr h) i

def checker : Checker spec := ⟨fun _ => isTrue trivial, primitive⟩

abbrev Decls := Declarations Nat Kind

/-- A certificate identifies the original parse, verified signatures
and typing derivation of the main block. -/
structure Checked (text : String) (decls : Decls) (i : Shape Kind) where
  program : Program
  parsed : Concrete.parse text = .ok program
  valid : checker.validate program.machine.dict decls
  output : Shape Kind
  code : HasType spec (signatures decls) program.main i output

structure Expanded (text : String) (i : Shape Kind) where
  program : Program
  parsed : Concrete.parse text = .ok program
  output : Shape Kind
  code : Finite spec program.machine.dict program.main i output

def check (text : String) (decls : Decls) (i : Shape Kind := []) : Option (Checked text decls i) :=
  match h : Concrete.parse text with
  | .error _ => none
  | .ok p =>
    if hv : checker.validate p.machine.dict decls then
      (checker.check (signatures decls) p.main i).map fun f => ⟨p, h, hv, f.1, f.2⟩
    else none

/-- No word annotations. By default the maximum nested call depth
is the number of entries produced by the batch compiler. -/
def expand (text : String) (i : Shape Kind := []) (depth : Option Nat := none) :
    Option (Expanded text i) :=
  match h : Concrete.parse text with
  | .error _ => none
  | .ok p =>
    (checker.expand p.machine.dict (depth.getD p.entries.length) p.main i).map
      fun f => ⟨p, h, f.1, f.2⟩

end Silmaril.Calculi.Forth.Typed.Integer
