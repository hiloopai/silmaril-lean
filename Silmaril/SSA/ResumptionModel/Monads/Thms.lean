module

public import Silmaril.SSA.ResumptionModel.Closure.Thms
import Silmaril.Proofs.SSA.ResumptionModel.Monads

/-! # The bounded complete Elgot submonad of Krishnaswami's named segments -/

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 P L X : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 X]
  {K : Type*} [Infinite K] {E : Seg.NEnv 𝔸 P L} (h : WaitBound K E)

/-- Restrict each result type to segments having the given bound at every position. -/
noncomputable def submonad : ElgotMonad.{u,u,u} 𝔸 := Proofs.submonad h

/-- Inclusion preserves the unit, sequencing, admissibility and the chosen iteration. -/
noncomputable def inclusion : (submonad h).Hom (Seg.segN 𝔸 E) := Proofs.inclusion h

theorem inclusion_injective : Function.Injective ((inclusion h).app (X := X)) :=
  Proofs.inclusion_injective h

theorem inclusion_range (a : (Seg.segN 𝔸 E).T X) :
    a ∈ Set.range (inclusion h).app ↔ Within K E a :=
  Proofs.inclusion_range h a

end Silmaril.SSA.ResumptionModel
