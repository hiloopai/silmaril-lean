module

public import Silmaril.SSA.AssertionPowerset.Lifting.Thms
public import Silmaril.SSA.AssertionPowerset.Instructions.Thms

/-! # Limits of conservation and relative completeness (S9, C4) -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset.Limits

open _root_.SSA CategoryTheory

abbrev State := Heap Nat Unit

/-- One unit effect and two pure constants. -/
abbrev sig : Sig where
  Base := Unit
  POp := Bool
  EOp := Unit
  psrc _ := .unit
  ptrg _ := .base ()
  esrc _ := .unit
  etrg _ := .unit

abbrev block : sig.LTy := .arr .unit

/-- The operation ignores the heap. The declared precondition may say less. -/
@[reducible] noncomputable def spec (S : Set State) : Spec State sig where
  impl.base _ := Bool
  impl.pop _ := ↾fun _ => false
  impl.eop _ := fun _ => ret PUnit.unit
  contract _ _ := ⟨Unit, fun _ => S, fun _ _ => Set.univ⟩

/-- An erased countermodel may distinguish the constants and fault on the
effect. Plain λ_lab has no contract premises. -/
@[reducible] noncomputable def separator : Spec State sig where
  impl.base _ := Bool
  impl.pop b := ↾fun _ => b
  impl.eop _ := fun _ => ⊤
  contract _ _ := ⟨Unit, fun _ => ∅, fun _ _ => Set.univ⟩

def perform : Lbl sig [] block block :=
  .lam (.op () .unit (.app .stoup .unit))

def spin : Lbl sig [] block block := .fix .stoup (.snd .stoup)

def jump (b : Bool) : Reg sig [] (.arr (.base ())) := .app .stoup (.pop b .unit)

end Silmaril.SSA.AssertionPowerset.Limits
