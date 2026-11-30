module

public import Silmaril.Logic.Checker.Defs
public import Silmaril.Logic.Smt.DPLLT.Calculus.Defs

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Calculus

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}
  {E : Uflia.Problem A → Type}

/-- Supply evidence for the assertions of the queried signed trail, for example using
`NelsonOppen.UfliaBridge.refutationChecker`. Missing or rejected evidence gives unknown. -/
def TheoryOracle.ofUfliaRefutations (checker : SoundChecker Uflia.Problem.Unsat E)
    (evidence : (σ : Trail atoms) → Option (E σ.toUflia)) : TheoryOracle atoms := fun σ =>
  match evidence σ with
  | none => none
  | some e =>
    if h : checker.check σ.toUflia e = true then some (.unsat (checker.sound h)) else none

end Silmaril.Logic.Smt.DPLLT.Calculus
