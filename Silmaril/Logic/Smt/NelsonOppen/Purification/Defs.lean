module

public import Silmaril.Logic.Smt.NelsonOppen.Purification.Interface
public import Silmaril.Logic.Smt.NelsonOppen.Purification.Program

@[expose] public section

/-!
# Purification over a common sorted signature

Every application occurrence introduces one fresh variable, with arguments processed first.
The defining equations go to the side owning their operation symbols. A relation goes to the
side owning its relation symbol. Equalities between variables go to the left side.
-/

namespace Silmaril.Logic.Smt.NelsonOppen

open Silmaril.Logic.Institution.Examples

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}

/-- Both formula lists hold in the respective reducts under the same assignment. -/
def Purification.Holds (out : Purification L R Γ) (M : FOL.Structure (L.sum R).toFOL)
    (ρ : ∀ i, M.carrier (out.scope i)) : Prop :=
  HoldsList ((FOL.Structure.reduct (L.inl R)).obj M) out.left ρ ∧
    HoldsList ((FOL.Structure.reduct (L.inr R)).obj M) out.right ρ

/-- Purify the finite conjunction, maintaining a common list of sorted variables. -/
def purify (input : List (Literal (L.sum R) Γ)) : Purification L R Γ :=
  (Purification.flatten input .refl).finish.output

end Silmaril.Logic.Smt.NelsonOppen
