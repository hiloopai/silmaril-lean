module

import Silmaril.Logic.Milawa.Level11.Envelope.Thms
import Silmaril.Logic.Milawa.Level10.Wrapper.Thms
import Silmaril.Logic.Milawa.Level9.Wrapper.Thms
import Silmaril.Logic.Milawa.Level8.Mixed.Thms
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

private def claim : Formula := .por (literal x) (literal (notTerm x))
private def splitMethod : Level1.Method := .ofName "CLAUSE.SPLIT-BLDR"
private def split : Level7.StepExtras := .split ⟨false, 0, 0, [x, notTerm x]⟩
private def core : Level8.Mixed.Core := .node splitMethod claim [] (.inherited split)
private def checks := Level9.Wrapper.CoreChecks.level8 Level8.Mixed.coreChecks
private def input : Appeal (Level8.Mixed.Core) :=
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

#print axioms checkContext_iff
#print axioms SourceContext.toLevel10
#print axioms checkContext_iff_level10
#print axioms staticChecks_iff
#print axioms proofp_iff
#print axioms proofp_level10_iff
#print axioms EnvironmentRow.check_iff
#print axioms Trace.envOk_iff
#print axioms skeletonOk_iff

end Silmaril.Milawa.Level11.Envelope.Tests
