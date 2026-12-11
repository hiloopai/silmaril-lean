module

public import Silmaril.Calculi.ForspControlCategory.RTL.Thms
public import Silmaril.Calculi.ForspControlCategory.ITree.Thms
public import Silmaril.Calculi.ForspControlCategory.Elgot.Thms

/-! # Programs that distinguish labels, arguments, ambient inputs and worlds -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory.Examples

open ForspControl
open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA (Region)

def split : Entries Bool 1 := fun _ =>
  .case (.op false (.var 0)) (.br 0 (.var 0)) (.br 1 (.var 0))

def finish : Entries Bool 2 := fun i =>
  if i.val = 0 then .br 0 (.inl (.var 0))
  else .br 0 (.op true (.pair (.var 0) (.var 1)))

/-- The second opcode records the incoming world inside the result. -/
def op : Op Nat Bool Nat
  | false, .atom 0, s => some (.inl .unit, s + 1)
  | false, .atom (n + 1), s => some (.inr (.atom n), s + 1)
  | true, x, s => some (.pair x (.atom s), s + 1)
  | _, _, _ => none

def execute (p : Program Nat Bool) (n : Nat) : Option (Value Nat × Nat) :=
  let st := frame [.sym .quote] ((0 : Fin 1), .atom n, 10)
  match Forsp.run rules (handler (fun _ => .atom 42) op) 2000 (p.start st) with
  | .done ⟨_, [.data (.val v), .sym .quote], t⟩ => some (v, t)
  | _ => none

/-- A local back edge with no external exit. -/
def spin : Region Bool := .cfg (.br 0 .unit) 1 fun _ => .br 0 (.var 0)

/-- Both instructions preserve their argument. Only the second can
also increment the world. -/
def choices : Native Nat Bool where
  W := Nat
  input := fun _ => .unit
  instr f x s y t := x = y ∧ (s = t ∨ (f = true ∧ t = s + 1))

def tick (f : Bool) : Region Bool := .br 1 (.op f (.var 0))

/-- Two graphs can return the same argument and store via distinct exits. -/
def jump (j : Nat) : SSA.LambdaRTL.CFG Unit Nat Unit := ⟨.term (.br j .unit), []⟩

end Silmaril.Calculi.ForspControlCategory.Examples
