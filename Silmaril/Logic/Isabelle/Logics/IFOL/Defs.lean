module

public import Silmaril.Logic.Isabelle.Logics.FOL.Defs

/-! # Isabelle/IFOL on the shared first-order object syntax -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.IFOL

/-- Intuitionistic rules, before FOL adds its single classical axiom. -/
def system : Consequence.DerivationSystem FOL.Seq :=
  ⟨FOL.Rule, fun r ps j => r ≠ .classical ∧ FOL.Step r ps j⟩

/-- Keep the judgments, labels and subproofs of every IFOL inference. -/
def toFOL : system.Hom FOL.system :=
  ⟨id, id, fun _ _ _ h => by rw [List.map_id]; exact h.2⟩

end Silmaril.Logic.Isabelle.Logics.IFOL
