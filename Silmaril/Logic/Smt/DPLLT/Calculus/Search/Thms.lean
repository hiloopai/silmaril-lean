module

public import Silmaril.Logic.Smt.DPLLT.Calculus.Search.Defs
import Silmaril.Proofs.Logic.Smt.DPLLT.Calculus.Search.Coverage

public section

namespace Silmaril.Logic.Smt.DPLLT.Calculus.Search

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}
variable {oracle : TheoryOracle atoms} {F : Problem atoms}

theorem LiveLeaf.total {start leaf : Trail atoms} (h : LiveLeaf F start leaf) : Total leaf :=
  Proofs.liveLeaf_total h

/-- Every returned verdict is sound by its calculus derivation. -/
theorem solve_sound {answer : CheckedResult oracle F []} (_ : solve oracle F = some answer) :
    answer.val.Holds F [] :=
  answer.sound

/-- Certified answers on the live Boolean leaves suffice to rule out unknown. -/
theorem solve_isSome (total : ∀ leaf, LiveLeaf F [] leaf → (oracle leaf).isSome = true) :
    (solve oracle F).isSome = true :=
  (Proofs.coverage oracle F []).1 total

/-- The policy refutes exactly when every live Boolean leaf has a checked theory conflict. -/
theorem solve_unsat_iff :
    IsUnsat (solve oracle F) ↔ ∀ leaf, LiveLeaf F [] leaf → oracle.Refutes leaf :=
  (Proofs.coverage oracle F []).2

end Silmaril.Logic.Smt.DPLLT.Calculus.Search
