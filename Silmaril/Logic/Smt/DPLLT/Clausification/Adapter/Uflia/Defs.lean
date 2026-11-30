module

public import Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Thms
public import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Thms
public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Example.Thms

@[expose] public section

/-! # A ground entailment query with a mixed theory leaf -/

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample

open NelsonOppen.UfliaBridge

def zeroEq : Uflia.Formula RefutationExample.signature :=
  .app (.eq .int) (fun _ => Uflia.Term.integer 0)

/-- `¬ (f (0 + 0) < f 0 ∧ 0 = 0)` in the original signature. -/
def goal : Uflia.Formula RefutationExample.signature :=
  .app .not (fun _ => .app .and (Fin.cases RefutationExample.assertion (fun _ => zeroEq)))

abbrev refutation := negatedGoal [] goal

def checker : SoundChecker Uflia.Problem.Unsat RefutationExample.ProofEvidence :=
  NelsonOppen.UfliaBridge.refutationChecker RefutationExample.valid
    (fun _ => RefutationExample.proofChecker) (fun _ => RefutationExample.proofChecker)

/-- Withhold all theory evidence for the same source query. -/
def missingOracle : Oracle refutation :=
  Calculus.TheoryOracle.ofUfliaRefutations checker (fun _ => none)

end Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.UfliaExample
