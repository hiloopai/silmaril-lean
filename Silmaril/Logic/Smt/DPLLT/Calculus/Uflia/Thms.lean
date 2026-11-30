module

public import Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Defs
public import Silmaril.Logic.Smt.DPLLT.Calculus.Thms

public section

namespace Silmaril.Logic.Smt.DPLLT.Calculus

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}
  {E : Uflia.Problem A → Type}

/-- Acceptance supplies an UNSAT receipt for the exact query. -/
theorem TheoryOracle.ofUfliaRefutations_refutes
    {checker : SoundChecker Uflia.Problem.Unsat E}
    {evidence : (σ : Trail atoms) → Option (E σ.toUflia)} {σ : Trail atoms}
    {e : E σ.toUflia} (supplied : evidence σ = some e) (accepted : checker.check σ.toUflia e = true) :
    (ofUfliaRefutations checker evidence).Refutes σ := by
  exact ⟨checker.sound accepted, by simp [ofUfliaRefutations, supplied, accepted]⟩

end Silmaril.Logic.Smt.DPLLT.Calculus
