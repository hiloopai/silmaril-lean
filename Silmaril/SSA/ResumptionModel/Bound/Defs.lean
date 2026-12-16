module

public import Silmaril.SSA.ResumptionModel.Comparison.Thms

/-! # Bounds on successful ends at each position of a named segment (G4) -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u

/-- Partial enumeration allows an empty set even when the index type is inhabited. -/
def Bounded (K : Type*) {A : Type*} (s : Set A) : Prop :=
  ∃ f : K → Option A, ∀ a ∈ s, ∃ k, f k = some a

/-- Independent of the result type. A position of the chosen environment
is part of an end, even when the tree never executes an action. -/
abbrev ExitCode (𝔸 : Type u) (S : ActSig.{u}) (P : Type u) :=
  Seg.Mark × Finset 𝔸 × Path S.R × P

end Silmaril.SSA.ResumptionModel
