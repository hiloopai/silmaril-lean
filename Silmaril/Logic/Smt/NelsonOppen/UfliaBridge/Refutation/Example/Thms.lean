module

public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Thms
public import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Example.Defs
import Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Example

public section

namespace Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.RefutationExample

open Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge.RefutationExample
  renaming checker → fixtureChecker, evidence → fixtureEvidence, accepted → fixtureAccepted

def checker : SoundChecker Uflia.Problem.Unsat ProofEvidence := fixtureChecker

def evidence : ProofEvidence [assertion] := fixtureEvidence

/-- Every arrangement is checked using the supplied local refutations. -/
theorem accepted : checker.check [assertion] evidence = true :=
  fixtureAccepted

end Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.RefutationExample
