module

public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Thms
public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Example.Defs
import Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Example

public section

namespace Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.RefutationExample

open Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge.RefutationExample
  renaming checker → fixtureChecker, evidence → fixtureEvidence, accepted → fixtureAccepted,
    valid → fixtureValid, evidence_isSome → fixtureEvidence_isSome

def checker : SoundChecker Uflia.Problem.Unsat ProofEvidence := fixtureChecker

def evidence : ProofEvidence [assertion] := fixtureEvidence

theorem valid : ValidBuiltinTheory theory := fixtureValid

theorem evidence_isSome (a : Arrangement (purify (mixedInput [assertion])).scope) :
    (evidence a).isSome = true :=
  fixtureEvidence_isSome a

/-- Every arrangement is checked using the supplied local refutations. -/
theorem accepted : checker.check [assertion] evidence = true :=
  fixtureAccepted

end Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.RefutationExample
