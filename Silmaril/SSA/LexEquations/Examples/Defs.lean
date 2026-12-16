module

public import Silmaril.SSA.LexEquations.Substitution.Thms
public import Silmaril.SSA.Krishnaswami.Model.Consistent.Thms

/-! # An impure unit-valued image
Neel Krishnaswami's relational model interprets the instruction by the empty relation.
-/

@[expose] public section

namespace SSA.LexEquations.Examples

/-- A single effectful instruction of type 1 → 1. -/
def sig : Sig where
  Base := Empty
  POp := Empty
  EOp := Unit
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc _ := .unit
  etrg _ := .unit

/-- This closed paper expression has effect ⊤. -/
def call : Tm sig .imp [] .unit := .eop () .unit

/-- Annotate the only free variable with the upper effect. -/
def slot : Bounds (S := sig) [.unit] := fun _ _ => .imp

/-- Substitute the effectful call for that occurrence. -/
def image : Images slot []
  | _, .z => call

end SSA.LexEquations.Examples
