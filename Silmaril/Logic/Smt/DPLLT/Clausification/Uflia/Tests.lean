module

import Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Thms
import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Thms
import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Example.Thms
meta import Silmaril.Logic.Smt.DPLLT.Calculus.Uflia.Defs
meta import Silmaril.Logic.Smt.DPLLT.Clausification.Adapter.Thms
meta import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Example.Thms

/-! An entailment example with a prechecked mixed theory receipt. -/

namespace Silmaril.Logic.Smt.DPLLT.Clausification.UfliaTests

open Calculus Adapter
open Silmaril.Logic.Smt.NelsonOppen.UfliaBridge

private abbrev goal : Uflia.Formula RefutationExample.signature :=
  .app .not (fun _ => RefutationExample.assertion)

private abbrev input := negatedGoal [] goal
private abbrev originalAtoms := (skeleton input).atoms
private abbrev positive : Literal originalAtoms := ⟨⟨0, by decide⟩, true⟩

private instance : DecidableEq (Literal originalAtoms) := fun ⟨i, p⟩ ⟨j, q⟩ =>
  decidable_of_iff (i = j ∧ p = q) (by simp)

-- The mixed fixture's pointwise acceptance proof supplies the receipt before execution.
private theorem checked : (Trail.toUflia [positive]).Unsat :=
  RefutationExample.checker.sound RefutationExample.accepted

private def oracle : Oracle input :=
  TheoryOracle.ofUfliaRefutations RefutationExample.proofChecker fun σ =>
    if h : σ = [positive] then some ⟨h.symm ▸ checked⟩ else none

private def entailment :
    Option (PLift ((Uflia.room RefutationExample.signature).Entails (sourceTheory []) goal)) :=
  proveEntailment [] goal none oracle

#guard entailment.isSome
#guard (proveEntailment [] goal none (fun _ => none)).isNone

/-- info: '_private.Silmaril.Logic.Smt.DPLLT.Clausification.Uflia.Tests.0.Silmaril.Logic.Smt.DPLLT.Clausification.UfliaTests.entailment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms entailment

end Silmaril.Logic.Smt.DPLLT.Clausification.UfliaTests
