module

public import Silmaril.SSA.ResourceLaws.Refill.Thms
public import Silmaril.SSA.AssertionPowerset.Framed.Thms
public import Mathlib.Order.WellFounded

/-! Neel Krishnaswami's second-order assertion tests, theory §5.1.
See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.ResourceLaws

open Nom SepAlg
open scoped Pointwise

variable {𝔸 A W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 A] [NomSepAlg 𝔸 W]

/-- Existential separation with a common witness for the assertion and the test. -/
def splitTest (F : Fam 𝔸 A W) (R : Set (A × W)) : Set W :=
  {w | ∃ x p g, p ∈ F.sat x ∧ (x, g) ∈ R ∧ Join g p w}

end SSA.ResourceLaws
