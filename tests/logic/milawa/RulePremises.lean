module

import Silmaril.Logic.Milawa.RulePremises.Thms
import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level9.Thms
import Silmaril.Logic.Milawa.Level10.Thms
import Silmaril.Logic.Milawa.Level11.Thms

open Silmaril.Milawa
open Silmaril.Milawa.Level8

private inductive Formula where
  | lit (n : Nat)
  | por (p q : Formula)
  deriving DecidableEq

private def clauses : ClauseSyntax Nat Formula := ⟨Formula.lit, Formula.por⟩

private def trace : TraceGoals Nat :=
  .step [.step [.force 1, .force 2, .force 3], .force 2, .force 4]

example : trace.collect = [3, 2, 1, 2, 4] := rfl
example : compileTracePremises trace = [3, 1, 2, 4] := rfl
example : matchesCompileTraceAppeal 7 trace 7 [3, 2, 1, 4] = false := rfl

private def first : CcStep Nat Formula :=
  ⟨2, [], [3], .rewrite 4 false (.force (.lit 5))⟩

private def older : CcStep Nat Formula :=
  ⟨1, [2], [], .rewrite 3 false (.step [.force (.lit 6), .force (.lit 5)])⟩

private def closed : CcStep Nat Formula := ⟨2, [], [3], .contradiction⟩

example : (CcSteps.mk first [older]).matchesAppeal clauses (.por (.lit 1) (.lit 2))
    [.por (.lit 4) (.lit 3), .lit 6, .lit 5] = true := rfl
example : (CcSteps.mk first [older]).matchesAppeal clauses (.por (.lit 1) (.lit 2))
    [.por (.lit 4) (.lit 3), .lit 5, .lit 6] = false := rfl
example : (CcSteps.mk closed [older]).matchesAppeal clauses (.por (.lit 1) (.lit 2))
    [.lit 6, .lit 5] = true := rfl
example : compatibleFrom clauses (closed.originalGoal clauses) [closed] = false := rfl

private def unchanged : CcSteps Nat Formula := ⟨⟨1, [], [], .rewrite 1 false (.step [])⟩, []⟩

example : unchanged.reuseResidual (Proof := fun _ : Formula => Nat)
    clauses (.cons 17 .nil) = some 17 := rfl

private def witnessList : ProofList (fun _ : Nat => Nat) [3, 1, 2, 4] :=
  .cons 30 (.cons 10 (.cons 20 (.cons 40 .nil)))

example : restoreTraceForced trace witnessList =
    some (.cons 30 (.cons 20 (.cons 10 (.cons 20 (.cons 40 .nil))))) := rfl

private def goalInputs : RulePremises Nat := ⟨some 5, [5]⟩
private def goalProofs : ProofList (fun _ : Nat => Nat) goalInputs.ordered :=
  .cons 10 (.cons 20 .nil)

example : (goalInputs.forcedProofs goalProofs).find 5 = some 20 := rfl
example : goalInputs.reuseResidual 5 goalProofs = some 10 := rfl

example : Level9.findWorld (fun (w : Nat × String) => w.1) 2
    [(1, "first"), (2, "selected"), (2, "later")] = some (2, "selected") := rfl

example : Level10.failWitness (Proof := fun _ : Nat => Nat) 5
    (.cons 10 .nil) = 10 := rfl
example : Level10.matchesSlowMetadata (some 5) (some 5) [2, 1] [1, 2, 1] = true := rfl

private def worldHistory : Level11.GoalHistory Nat :=
  .step "RESTRICT" [1, 1, 2] (.step "E/D" [1, 1, 2] (.initial [1, 1, 2]))

private def worldProofs : ProofList (fun _ : Nat => Nat) worldHistory.current :=
  .cons 11 (.cons 12 (.cons 20 .nil))

example : worldHistory.reuseWorldConclusion 1 worldProofs = some 11 := rfl
example : worldHistory.matchesAppeal 1 [1, 2, 1] = false := rfl
example : Level11.exportedTactic "SKIP-ALL" = false := rfl
example : (Level11.GoalHistory.step "RESTRICT" [1, 2] (.initial [2, 1])).worldOnly = false := rfl

#print axioms ProofList.find_isSome
#print axioms ProofList.select_isSome
#print axioms RulePremises.reuseResidual_isSome
#print axioms mem_keepLast
#print axioms keepLast_nodup
#print axioms mem_mergeForced
#print axioms compatibleFrom_iff
#print axioms matchesCcSteps_iff
#print axioms compatible_tail_has_residual
#print axioms restoreForced_isSome
#print axioms reuseResidual_isSome
#print axioms matchesCompileTrace_iff
#print axioms restoreTraceForced_isSome
#print axioms Level9.findWorld_first
#print axioms Level9.selected_world_mem
#print axioms Level9.matchesResult_iff
#print axioms Level9.reuseUnchanged_isSome
#print axioms Level10.matchesAppeal_iff
#print axioms Level10.matchesSlowMetadata_iff
#print axioms Level10.failWitness_cons
#print axioms Level11.matchesAppeal_iff
#print axioms Level11.reuseWorldGoals_isSome
#print axioms Level11.reuseWorldConclusion_isSome
