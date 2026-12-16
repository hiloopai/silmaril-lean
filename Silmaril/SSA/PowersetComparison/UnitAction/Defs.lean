module

public import Silmaril.SSA.PowersetComparison.Closure.Thms
public import Silmaril.SSA.AssertionPowerset.Ghost.Thms

/-! A data-free instance of Neel Krishnaswami's powerset question C3.
The contract is fixed and the implementation varies. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace Silmaril.SSA.PowersetComparison.UnitAction

open _root_.SSA SSA.SepAlg AssertionPowerset

abbrev State := Heap ℕ Unit

/-- No base data, no pure symbols and one unit effect. -/
abbrev sig : Sig where
  Base := Empty
  POp := Empty
  EOp := Unit
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc _ := .unit
  etrg _ := .unit

/-- The call can block. On return it leaves every frame intact. -/
@[reducible] noncomputable def spec (c : Beh State Unit) : Spec State sig where
  impl.base := Empty.elim
  impl.pop p := p.elim
  impl.eop _ := fun _ => c
  contract _ _ := ⟨Unit, fun _ => {emp}, fun _ _ => {emp}⟩

def once : Reg sig [] (.arr .unit) := .op () .unit (.app .stoup .unit)
def twice : Reg sig [] (.arr .unit) := .op () .unit (.op () .unit (.app .stoup .unit))

end Silmaril.SSA.PowersetComparison.UnitAction
