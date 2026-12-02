module

import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Thms

open Silmaril.Milawa
open Silmaril.Milawa.Builders
open Silmaril.Milawa.ClauseRules

namespace Silmaril.Milawa.Level8.Wrapper.Tests

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def definition : Definition := ⟨"F", ["X"], x⟩
private def stray : Definition := ⟨"F", ["X"], y⟩
private def ctx : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1)]
  definitions := [stray]
  axioms := Source.axiomGates ++ [definition.equation]
  theorems := Source.theoremGates

private def prior : Level6.PriorStep Level1.Extras := Level1.step

private theorem priorSound : prior.Sound := by
  intro context method claim children extras _ accepted proved
  exact .step accepted proved

private def claim : Formula := .por (literal x) (literal (notTerm x))
private def splitMethod : Level1.Method := .ofName "CLAUSE.SPLIT-BLDR"
private def split : Level7.StepExtras Level1.Extras :=
  .split ⟨false, 0, 0, [x, notTerm x]⟩
private def core : Level7.Appeal Level1.Extras := .node splitMethod claim [] split
private def inputs : Appeal (Level7.Appeal Level1.Extras) :=
  ⟨"LEVEL8.PROOFP", claim, [], some ([definition], core)⟩

example : Source.axiomGates.length = 7 ∧ Source.theoremGates.length = 42 := by decide +kernel

example : proofp (CoreChecks.level7 prior) ctx inputs = true := by decide +kernel

example : (Level7.level prior).Accepts ctx core claim := by
  have accepted : proofp (CoreChecks.level7 prior) ctx inputs = true := by decide +kernel
  obtain ⟨defs, inherited, eq, proved⟩ := proofp_level7 accepted
  have same : some ([definition], core) = some (defs, inherited) := eq
  cases same
  exact proved

example : Source.axiomGates.all (fun f =>
    !checkContext {ctx with axioms := ctx.axioms.erase f}) = true := by decide +kernel

example : Source.theoremGates.all (fun f =>
    !checkContext {ctx with theorems := ctx.theorems.erase f}) = true := by decide +kernel

example : ["NOT", "EQUAL", "IFF", "IF"].all (fun name =>
    !checkContext {ctx with arities := (name, 0) :: ctx.arities}) = true := by decide +kernel

example : checkContext {ctx with arities := ctx.arities ++ [("IF", 0)]} = true := by decide +kernel

example : proofp (CoreChecks.level7 prior) {ctx with theorems := Level6.Source.theoremGates}
    inputs = false := by decide +kernel

example : proofp (CoreChecks.level7 prior) {ctx with axioms := Source.axiomGates}
    inputs = false := by decide +kernel

example : checkDefinitions ctx [definition, definition] = true := by decide +kernel

example : checkDefinitions {ctx with axioms := stray.equation :: ctx.axioms} [stray] = false :=
  by decide +kernel

example : checkDefinitions {ctx with arities := ("F", 2) :: ctx.arities} [definition] = false :=
  by decide +kernel

example : proofp (CoreChecks.level7 prior) ctx {inputs with method := "OTHER"} = false :=
  by decide +kernel

example : proofp (CoreChecks.level7 prior) ctx {inputs with children := [core]} = false :=
  by decide +kernel

example : proofp (CoreChecks.level7 prior) ctx {inputs with extras := none} = false :=
  by decide +kernel

example : proofp (CoreChecks.level7 prior) ctx {inputs with claim := literal x} = false :=
  by decide +kernel

example : level7Appealp (Level7.Appeal.node (Prior := Unit) .axiom
    (.pequal (.var "T") x) [] .malformed) = false := by decide +kernel

private def traceMethod : Level1.Method := .ofName "RW.COMPILE-TRACE"

private def localHooks : LocalChecks Unit Unit :=
  ⟨fun env _ _ _ => env.defs.length == 1, fun _ _ _ _ => false⟩

example : step prior localHooks ctx [definition] traceMethod claim [] (.compileTrace ()) = true :=
  by decide +kernel

example : step prior localHooks ctx [] traceMethod claim [] (.compileTrace ()) = false :=
  by decide +kernel

example : step (Prior := Unit) (fun _ _ _ _ _ => true) localHooks ctx [] traceMethod claim []
    (.inherited (.inherited (.inherited ()))) = false := by decide +kernel

private def reject : LocalGuard Unit := fun _ _ _ _ => false
private theorem rejectSound : reject.Sound := by
  intro context defs f children value ready valid accepted
  contradiction

private def noLocal : LocalChecks Unit Unit := ⟨reject, reject⟩

example : Level1.Derives ctx claim := by
  have traceSound : noLocal.compileTrace.Sound := @rejectSound
  have ccstepSound : noLocal.ccstepList.Sound := @rejectSound
  have accepted : step prior noLocal ctx [definition] splitMethod claim [] (.inherited split) =
      true := by decide +kernel
  exact step_derives (checks := noLocal) (prior := prior) priorSound (@traceSound) (@ccstepSound)
    ((checkContext_iff ctx).1 (by decide +kernel))
    ((checkDefinitions_iff ctx [definition]).1 (by decide +kernel)) accepted (by simp)

#print axioms SourceContext.toLevel7
#print axioms checkContext_iff
#print axioms checkContext_toLevel7
#print axioms checkDefinitions_iff
#print axioms proofp_iff
#print axioms proofp_context_toLevel7
#print axioms proofp_level7
#print axioms step_derives

end Silmaril.Milawa.Level8.Wrapper.Tests
