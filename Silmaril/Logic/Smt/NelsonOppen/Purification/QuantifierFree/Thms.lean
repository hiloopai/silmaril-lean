module

public import Silmaril.Logic.Smt.NelsonOppen.Purification.Defs
public import Silmaril.Logic.Smt.NelsonOppen.StableInfinite.Defs
import Silmaril.Logic.Smt.NelsonOppen.Purification.QuantifierFree.Proofs

public section

namespace Silmaril.Logic.Smt.NelsonOppen

variable {S : Type} {L R : Language S} {k : Nat} {Γ : Fin k → S}

/-- Purification produces quantifier-free formulas on both sides in the extended scope. -/
theorem purify_quantifierFree (input : List (Literal (L.sum R) Γ)) :
    (∀ φ ∈ (purify input).left, StableInfinite.QuantifierFree φ) ∧
      (∀ ψ ∈ (purify input).right, StableInfinite.QuantifierFree ψ) :=
  Purification.QuantifierFreeProofs.finish_quantifierFree (Purification.flatten input .refl)

end Silmaril.Logic.Smt.NelsonOppen
