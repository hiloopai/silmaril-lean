module

public import Silmaril.SSA.RangeCSL.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Model.Thms

/-! # Byte assertions for Neel Krishnaswami's concurrent calculus -/

@[expose] public section

namespace Silmaril.SSA.RangeCSL

open _root_.SSA Ref

variable {V A : Type} [DecidableEq A] [Infinite A] {S : Sig}
  {I : Model A S (Heap V)} {Γ : Ctx S}

/-- Closed state assertion. The lift contributes no handle, lock or obligation. -/
def assertion (T : ThrModel I) (P : Set (Heap V)) : CAssn T Γ :=
  liftA T ⟨fun _ => P, fun _ _ _ h => h⟩

def bytes (T : ThrModel I) (q : Share) (d n : Nat) (v : Nat → V) : CAssn T Γ :=
  assertion T (owns q d n v)

end Silmaril.SSA.RangeCSL
