module

import Silmaril.Logic.Milawa.Level10.Wrapper.Thms
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Thms

open Silmaril.Milawa
open Silmaril.Milawa.Builders (literal)
open Silmaril.Milawa.ClauseRules

namespace Silmaril.Milawa.Level10.Wrapper.Tests

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def envelopeDef : Definition := ⟨"F", ["X"], x⟩
private def worldDef : Definition := ⟨"G", ["X"], x⟩
private def malformedDef : Definition := ⟨"F", ["X"], y⟩

private def rule : Rule :=
  ⟨"RULE", "REWRITE", [], "IFF", x, y, [], []⟩

private def world : World :=
  { index := 7, betamode := "ALL", defs := [worldDef], allrules := [rule] }

private def shadow : World := { world with betamode := "NIL" }

private def ctx : Context where
  axioms := Source.axiomGates ++ [envelopeDef.equation, worldDef.equation]
  theorems := Source.theoremGates ++ [rule.formula]
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1), ("G", 1)]
  definitions := [malformedDef]

private def prior : Level6.PriorStep Level1.Extras := Level1.step

private theorem priorSound : prior.Sound := by
  intro context method claim children extras _ accepted proved
  exact .step accepted proved

private def claim : Formula := .por (literal x) (literal (notTerm x))
private def splitMethod : Level1.Method := .ofName "CLAUSE.SPLIT-BLDR"
private def split : Level7.StepExtras Level1.Extras := .split ⟨false, 0, 0, [x, notTerm x]⟩
private def core : Level7.Appeal Level1.Extras := .node splitMethod claim [] split

private def checks8 := Level8.Wrapper.CoreChecks.level7 prior
private def checks := Level9.Wrapper.CoreChecks.level8 checks8

private def envelope : Level9.Wrapper.EnvelopeExtras (Level7.Appeal Level1.Extras) :=
  ⟨[envelopeDef], [world, shadow], core⟩

private def input : Appeal (Level7.Appeal Level1.Extras) :=
  ⟨"LEVEL10.PROOFP", claim, [], some envelope⟩

private def input9 : Appeal (Level7.Appeal Level1.Extras) :=
  { input with method := "LEVEL9.PROOFP" }

example : Source.axiomGates.length = 7 ∧ Source.theoremGates.length = 42 := by decide +kernel

example : Source.axiomGates.all (fun f =>
    !checkContext { ctx with axioms := ctx.axioms.erase f }) = true := by decide +kernel

example : Source.theoremGates.all (fun f =>
    !checkContext { ctx with theorems := ctx.theorems.erase f }) = true := by decide +kernel

example : ["NOT", "EQUAL", "IFF", "IF"].all (fun name =>
    !checkContext { ctx with arities := (name, 0) :: ctx.arities }) = true := by decide +kernel

example : checkContext { ctx with arities := ctx.arities ++ [("IF", 0)] } = true :=
  by decide +kernel

example : proofp checks ctx input = true := by decide +kernel
example : Level9.Wrapper.proofp checks ctx input9 = true :=
  ((proofp_level9_iff checks ctx input).1 (by decide +kernel)).2
example : Level9.Wrapper.proofp checks ctx input = false := by decide +kernel
example : proofp checks ctx input9 = false := by decide +kernel
example : proofp checks ctx { input with children := [core] } = false := by decide +kernel
example : proofp checks ctx { input with extras := none } = false := by decide +kernel
example : proofp checks ctx { input with claim := literal x } = false := by decide +kernel

example : Level8.Wrapper.proofp checks8 ctx
    ⟨"LEVEL8.PROOFP", claim, [], some ([envelopeDef], core)⟩ = true := by
  have accepted : Level9.Wrapper.proofp checks ctx input9 = true := by decide +kernel
  obtain ⟨_, _, e, decoded, _, lower⟩ :=
    (Level9.Wrapper.proofp_level8_iff checks8 ctx input9).1 accepted
  have same : some envelope = some e := decoded
  cases Option.some.inj same
  exact lower

private def scopedChecks : CoreChecks Formula :=
  ⟨id, Formula.syntaxOk, fun live worlds defs _ =>
    (World.find 7 worlds).any (fun w => w.betamode == "ALL") &&
    defs.map Definition.equation == [envelopeDef.equation] &&
    live.axioms.contains worldDef.equation⟩

private def scopedInput : Appeal Formula :=
  ⟨"LEVEL10.PROOFP", claim, [], some ⟨[envelopeDef], [world, shadow], claim⟩⟩

example : proofp scopedChecks ctx scopedInput = true := by decide +kernel
example : proofp scopedChecks ctx
    { scopedInput with extras := some ⟨[envelopeDef], [shadow, world], claim⟩ } = false := by decide +kernel
example : proofp scopedChecks ctx
    { scopedInput with extras := some ⟨[worldDef], [world, shadow], claim⟩ } = false := by decide +kernel
private def malformedClaim : Formula := .pequal (.var "NIL") x
private def malformedInput : Appeal Formula :=
  ⟨"LEVEL10.PROOFP", malformedClaim, [], some ⟨[envelopeDef], [world], malformedClaim⟩⟩

example : proofp scopedChecks ctx malformedInput = false := by decide +kernel

example : proofp checks { ctx with axioms := ctx.axioms.erase envelopeDef.equation }
    input = false := by decide +kernel
example : staticChecks { ctx with axioms := malformedDef.equation :: ctx.axioms }
    [malformedDef] [] = false := by decide +kernel
example : staticChecks { ctx with arities := ("F", 2) :: ctx.arities }
    [envelopeDef] [] = false := by decide +kernel

example : proofp checks { ctx with axioms := ctx.axioms.erase worldDef.equation }
    input = false := by decide +kernel
example : proofp checks { ctx with theorems := ctx.theorems.erase rule.formula }
    input = false := by decide +kernel
example : proofp checks { ctx with arities := ("G", 2) :: ctx.arities }
    input = false := by decide +kernel

-- Validation includes the shadowed world even though lookup never selects it.
private def invalidShadow : World := { shadow with noexec := ["NIL"] }

example : Level9.Wrapper.proofp checks ctx
    { input9 with extras := some { envelope with worlds := [world, invalidShadow] } } = false :=
  by decide +kernel
example : proofp checks ctx
    { input with extras := some { envelope with worlds := [] } } = true := by decide +kernel

private def other : Formula := .pequal x y

private def guards8 : Level8.Wrapper.LocalChecks Unit Unit :=
  ⟨fun env f children _ => (env.defs.map Definition.equation == [envelopeDef.equation]) &&
      decide (children = [f, other]),
    fun _ _ _ _ => false⟩

private theorem traceSound : guards8.compileTrace.Sound := by
  intro context defs f children value ready valid accepted proved
  have ordered : children = [f, other] :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2
  exact proved f (by simp [ordered])

private theorem ccstepSound : guards8.ccstepList.Sound := by
  intro context defs f children value ready valid accepted
  contradiction

private def guards9 : Level9.Wrapper.LocalGuard :=
  fun worlds arities f children e =>
    (World.find e.worldIndex worlds).any (fun w => w.betamode == "ALL") &&
    arities.lookup "G" == some 1 && e.original == [x] && e.result == [y] &&
    e.theoryName == "TEST" && decide (children = [f, other])

private theorem urewriteSound : Level9.Wrapper.WorldGuard.Sound guards9 := by
  intro context worlds f children value ready valid accepted proved
  have ordered : children = [f, other] :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2
  exact proved f (by simp [ordered])

private def guards10 : LocalGuard (List Formula) :=
  fun worlds arities f children e =>
    (World.find e.worldIndex worlds).any (fun w => w.betamode == "ALL") &&
    arities.lookup "G" == some 1 && e.plan == children && decide (children = [f, other])

private theorem crewriteSound : Level9.Wrapper.WorldGuard.Sound guards10 := by
  intro context worlds f children value ready valid accepted proved
  have ordered : children = [f, other] :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2
  exact proved f (by simp [ordered])

private def runStep := step prior guards8 guards9 guards10 ctx [world, shadow] [envelopeDef]
private def urewrite : Level9.Wrapper.UrewriteExtras := ⟨[x], [y], "TEST", 7⟩
private def plan : PlanExtras (List Formula) := ⟨7, [claim, other]⟩

example : runStep (.ofName "RW.COMPILE-TRACE") claim [claim, other]
    (.inherited (.inherited (.compileTrace ()))) = true := by decide +kernel
example : runStep Level9.Wrapper.localMethod claim [claim, other] (.inherited (.urewrite urewrite)) =
    true := by decide +kernel
example : runStep localMethod claim [claim, other] (.crewrite plan) = true := by decide +kernel
example : runStep localMethod claim [other, claim] (.crewrite plan) = false := by decide +kernel
example : runStep localMethod claim [claim, other] (.crewrite { plan with worldIndex := 8 }) =
    false := by decide +kernel
example : runStep localMethod claim [claim, other] (.inherited (.urewrite urewrite)) = false :=
  by decide +kernel
example : runStep Level9.Wrapper.localMethod claim [claim, other]
    (.inherited (.inherited (.compileTrace ()))) = false := by decide +kernel
example : runStep localMethod claim [claim, other] .malformed = false := by decide +kernel

-- The one-step hook sees arities, rather than rerunning the wrapper's membership gates.
example : step prior guards8 guards9 guards10 { ctx with axioms := [] } [world, shadow] []
    localMethod claim [claim, other] (.crewrite plan) = true := by decide +kernel

-- An inherited Level 7 step uses the original context through both dispatchers.
example : Level1.Derives ctx claim :=
  step_derives (prior := prior) (level8 := guards8) (level9 := guards9) (localCheck := guards10)
    priorSound traceSound ccstepSound urewriteSound crewriteSound
    (show SourceContext ctx from (checkContext_iff ctx).1 (by decide +kernel))
    ((Level8.Wrapper.checkDefinitions_iff ctx [envelopeDef]).1 (by decide +kernel))
    ((Level9.Wrapper.worldsOk_iff ctx [world, shadow]).1 (by decide +kernel))
    (show runStep splitMethod claim [] (.inherited (.inherited (.inherited split))) = true
      by decide +kernel)
    (by simp)

#print axioms Level9.Wrapper.SourceContext.toLevel8
#print axioms Level9.Wrapper.checkContext_iff
#print axioms Level9.Wrapper.worldsOk_iff
#print axioms Level9.Wrapper.staticChecks_iff
#print axioms Level9.Wrapper.proofpWithMethod_iff
#print axioms Level9.Wrapper.proofp_iff
#print axioms Level9.Wrapper.proofp_level8_iff
#print axioms Level9.Wrapper.step_inherited
#print axioms Level9.Wrapper.step_inherited_derives
#print axioms Level9.Wrapper.step_derives
#print axioms SourceContext.toLevel9
#print axioms checkContext_iff
#print axioms staticChecks_iff
#print axioms proofp_iff
#print axioms proofp_level9_iff
#print axioms step_inherited
#print axioms step_inherited_derives
#print axioms step_derives

end Silmaril.Milawa.Level10.Wrapper.Tests
