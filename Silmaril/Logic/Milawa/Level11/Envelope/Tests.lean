module

import Silmaril.Logic.Milawa.Level11.Envelope.Thms
import Silmaril.Logic.Milawa.Level10.Wrapper.Thms
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms
import Silmaril.Logic.Milawa.Level8.Wrapper.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Thms

open Silmaril.Milawa
open Silmaril.Milawa.Builders (literal)
open Silmaril.Milawa.ClauseRules

namespace Silmaril.Milawa.Level11.Envelope.Tests

private def x : Term := .var "X"
private def envelopeDef : Definition := ⟨"F", ["X"], x⟩
private def worldDef : Definition := ⟨"G", ["X"], x⟩
private def stray : Definition := ⟨"H", ["X"], .var "Y"⟩
private def world : World := { index := 3, defs := [worldDef] }
private def invalidWorld : World := { world with noexec := ["NIL"] }

private def ctx : Context where
  axioms := Source.axiomGates ++ [envelopeDef.equation, worldDef.equation, literal x]
  theorems := Source.theoremGates
  arities := Source.fixedArities ++ [("F", 1), ("G", 1)]
  definitions := [stray]

private def prior : Level6.PriorStep Level1.Extras := Level1.step

private theorem priorSound : prior.Sound := by
  intro context method claim children extras _ accepted proved
  exact .step accepted proved

private def claim : Formula := .por (literal x) (literal (notTerm x))
private def splitMethod : Level1.Method := .ofName "CLAUSE.SPLIT-BLDR"
private def split : Level7.StepExtras Level1.Extras := .split ⟨false, 0, 0, [x, notTerm x]⟩
private def core : Level7.Appeal Level1.Extras := .node splitMethod claim [] split
private def checks := Level9.Wrapper.CoreChecks.level8 (Level8.Wrapper.CoreChecks.level7 prior)
private def input : Appeal (Level7.Appeal Level1.Extras) :=
  ⟨"LEVEL11.PROOFP", claim, [], some ⟨[envelopeDef], [world], core⟩⟩

example : Source.axiomGates.length = 8 ∧ Source.theoremGates.length = 43 ∧
    Source.fixedArities.length = 10 := by decide +kernel

example : Source.axiomGates.all (fun f =>
    !checkContext { ctx with axioms := ctx.axioms.erase f }) = true := by decide +kernel
example : Source.theoremGates.all (fun f =>
    !checkContext { ctx with theorems := ctx.theorems.erase f }) = true := by decide +kernel
example : Source.fixedArities.all (fun (name, _) =>
    !checkContext { ctx with arities := (name, 0) :: ctx.arities }) = true := by decide +kernel
example : checkContext { ctx with arities := ctx.arities ++ [("ORD<", 0)] } = true :=
  by decide +kernel

example : proofp checks ctx input = true := by decide +kernel
example : proofp checks ctx { input with method := "LEVEL10.PROOFP" } = false := by decide +kernel
example : proofp checks ctx { input with children := [core] } = false := by decide +kernel
example : proofp checks ctx { input with extras := none } = false := by decide +kernel
example : proofp checks ctx { input with claim := literal x } = false := by decide +kernel
example : proofp checks { ctx with axioms := ctx.axioms.erase envelopeDef.equation } input = false :=
  by decide +kernel
example : proofp checks ctx { input with extras := some ⟨[envelopeDef], [world, invalidWorld], core⟩ } =
    false := by decide +kernel
example : proofp checks { ctx with axioms := ctx.axioms.erase worldDef.equation } input = false :=
  by decide +kernel
example : staticChecks { ctx with arities := ("G", 2) :: ctx.arities } [envelopeDef] [world] =
    false := by decide +kernel

private def missingDelta : Context := { ctx with theorems := ctx.theorems.erase Source.fertilizeLemma }

example : proofp checks missingDelta input = false ∧
    Level10.Wrapper.proofp checks missingDelta { input with method := "LEVEL10.PROOFP" } = true :=
  by decide +kernel
example : Level10.Wrapper.proofp checks ctx { input with method := "LEVEL10.PROOFP" } = true :=
  ((proofp_level10_iff checks ctx input).1 (by decide +kernel)).2.2

private def illegal : Term := .call "MISSING" .nil
private def yt : Term := .var "Y"
private def noHook : TacticChecks (Option EnvironmentRow) :=
  ⟨fun _ _ old new => old == new, id⟩
private def original : Trace (Option EnvironmentRow) := .original [[x], [yt], [x]]
private def rows : List Formula := [literal x, literal yt, literal x]

example : skeletonOk noHook ctx [] original (literal yt) rows = true := by decide +kernel
example : skeletonOk noHook ctx [] original (literal yt) [literal x, literal x, literal yt] = false :=
  by decide +kernel
example : skeletonOk noHook ctx [] original (literal yt) [literal x, literal yt] = false :=
  by decide +kernel
example : skeletonOk noHook ctx [] original claim rows = false := by decide +kernel
example : skeletonOk noHook ctx [] (.original [[]]) (literal x) [] = false := by decide +kernel
example : skeletonOk noHook ctx [] (.step [[x]] none original) (literal x) [literal x] = false :=
  by decide +kernel

private def oldBad : Trace (Option EnvironmentRow) :=
  .step original.goals none (.step original.goals (some (.generalize illegal)) original)

example : oldBad.arityOk ctx = true ∧ oldBad.envOk noHook.envRow ctx = false := by decide +kernel
example : skeletonOk noHook ctx [] oldBad (literal x) rows = false := by decide +kernel

private def acceptingRows : TacticChecks (Option EnvironmentRow) := ⟨fun _ _ _ _ => true, id⟩

example : skeletonOk acceptingRows ctx [] (.step [[x]] none (.original [[illegal]]))
    (literal illegal) [literal x] = false := by decide +kernel
example : (EnvironmentRow.conditionalEqsubst x illegal x).check ctx = false := by decide +kernel
example : (EnvironmentRow.fertilize illegal x).check ctx = false := by decide +kernel
example : (EnvironmentRow.induct x [x] [[[("X", illegal)]]]).check ctx = false := by decide +kernel

private def useAppeal : Level1.Appeal := .node .axiom (literal x) [] .none

example : (EnvironmentRow.use useAppeal).check ctx = true := by decide +kernel
example : (EnvironmentRow.use useAppeal).check
    { ctx with axioms := ctx.axioms.erase (literal x) } = false := by decide +kernel

private def guard8 : Level8.Wrapper.LocalGuard Unit := fun _ _ _ _ => false
private def checks8 : Level8.Wrapper.LocalChecks Unit Unit := ⟨guard8, guard8⟩
private def guard9 : Level9.Wrapper.LocalGuard := fun _ _ _ _ _ => false
private def guard10 : Level10.Wrapper.LocalGuard Unit := fun _ _ _ _ _ => false

private theorem guard8Sound : guard8.Sound := by
  intro context defs f children value ready valid accepted
  contradiction
private theorem guard9Sound : Level9.Wrapper.WorldGuard.Sound guard9 := by
  intro context worlds f children value ready valid accepted
  contradiction
private theorem guard10Sound : Level9.Wrapper.WorldGuard.Sound guard10 := by
  intro context worlds f children value ready valid accepted
  contradiction

private def runStep := step prior checks8 guard9 guard10 noHook ctx [world] [envelopeDef]

example : runStep localMethod (literal x) rows (.skeleton original) = true := by decide +kernel
example : runStep localMethod (literal x) rows (.inherited .malformed) = false := by decide +kernel
example : runStep splitMethod (literal x) rows (.skeleton original) = false := by decide +kernel

example : Level1.Derives ctx claim :=
  step_inherited_derives (prior := prior) (level8 := checks8) (level9 := guard9)
    (level10 := guard10) (checks := noHook) (worlds := [world]) (method := splitMethod) priorSound (@guard8Sound) (@guard8Sound)
    (@guard9Sound) (@guard10Sound)
    ((checkContext_iff ctx).1 (by decide +kernel))
    ((Level8.Wrapper.checkDefinitions_iff ctx [envelopeDef]).1 (by decide +kernel))
    ((Level9.Wrapper.worldsOk_iff ctx [world]).1 (by decide +kernel)) (by decide +kernel)
    (show runStep splitMethod claim [] (.inherited (.inherited (.inherited (.inherited split)))) =
      true by decide +kernel)
    (by simp)

#print axioms checkContext_iff
#print axioms SourceContext.toLevel10
#print axioms checkContext_iff_level10
#print axioms staticChecks_iff
#print axioms proofp_iff
#print axioms proofp_level10_iff
#print axioms EnvironmentRow.check_iff
#print axioms Trace.envOk_iff
#print axioms skeletonOk_iff
#print axioms step_skeleton_iff
#print axioms step_inherited
#print axioms step_inherited_derives

end Silmaril.Milawa.Level11.Envelope.Tests
