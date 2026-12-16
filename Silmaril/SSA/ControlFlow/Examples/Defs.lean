module

public import Silmaril.SSA.ControlFlow.Native.Defs

/-! Two edges with the same target can carry different SSA arguments.
Their RTL implementation writes the incoming packet to a shared register.
The third implementation uses explicit block addresses. -/

@[expose] public section
namespace Silmaril.SSA.ControlFlow.Examples
open Silmaril.MLIR

abbrev Word := BitVec 32
def i32 : Arith.Width := ⟨32, by decide⟩

inductive Label : List Arith.Width → Type where
  | join : Label [i32]

def eval : Pure.Eval (fun _ _ => Empty) := fun op _ => nomatch op

def selectSSA : CF.Cfg (fun _ _ => Empty) Label [Pure.i1, i32, i32] [i32] where
  entry := .terminator (.condBr .here
    ⟨.join, .cons (.there .here) .nil⟩
    ⟨.join, .cons (.there (.there .here)) .nil⟩)
  block l := match l with
    | .join => .terminator (.ret (.cons .here .nil))

def inputs (c : Bool) (x y : Word) : Arith.Env [Pure.i1, i32, i32] :=
  .cons (if c then 1#1 else 0#1) (.cons x (.cons y .nil))

inductive Reg where
  | cond | left | right | scratch | result
  deriving DecidableEq

abbrev Store := Reg → Word

def registers (c : Bool) (x y : Word) : Store
  | .cond => if c then 1 else 0
  | .left => x
  | .right => y
  | _ => 0

/-- Only variable reads and the case split are used here. -/
def model : LambdaRTL.Model Empty Option Word where
  unit := 0
  inl := id
  inr := id
  pair := fun _ _ => 0
  unpair := fun _ => none
  split v := some (if v = 1 then .inl v else .inr v)
  app f := nomatch f
  abort _ := none

def selectRTL : LambdaRTL.CFG Reg Nat Empty where
  entry := .term (.case (.val (.var .cond)) .scratch (.br 1 (.var .left))
    .scratch (.br 1 (.var .right)))
  blocks := [(1, ⟨.result, .term (.br 2 (.var .result))⟩)]

/-- Executable address-level model. PC 16 copies the selected value,
PC 20 jumps to the declared exit at 32. Other PCs have no successor. -/
def selectPC : Driver (Nat × Store) (Nat × Store) Nat Nat where
  label := Prod.fst
  exit := Prod.fst
  next := fun (pc, σ) =>
    if pc = 16 then
      let value := if σ .cond = 1 then σ .left else σ .right
      some (.inl (20, LambdaRTL.upd σ .result value))
    else if pc = 20 then some (.inr (32, σ)) else none

end Silmaril.SSA.ControlFlow.Examples
