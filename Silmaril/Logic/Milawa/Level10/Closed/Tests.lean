module

import Silmaril.Logic.Milawa.Level10.Thms

namespace Silmaril.Milawa.Level10.ClosedTests

open ClauseRewrite
open Level1 (Appeal)

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def target : Term := binary "F" x y
private def fx : Formula := forcedFormula x
private def fy : Formula := forcedFormula y

private def selectedRule : Rule :=
  ⟨"FORCED-TEST", "OUTSIDE", [⟨x, .strong, false, 0⟩, ⟨y, .weak, false, 0⟩,
    ⟨x, .strong, false, 0⟩], "IFF", target, trueTerm, [], []⟩

private def world : World :=
  { index := 7, forcingp := true,
    theories := [("SELECTED", .node "F" .empty .empty [("OUTSIDE", [selectedRule])])] }

private def compiledFx : Formula := literal (binary "EQUAL" (iffTrue x) trueTerm)
private def compiledFy : Formula := literal (binary "EQUAL" (iffTrue y) trueTerm)

private def ctx : Context :=
  { arities := [("F", 2), ("IFF", 2), ("NOT", 1), ("EQUAL", 2)],
    axioms := [literal trueTerm, fx, fy, equalWhenDiff, compiledFx, compiledFy],
    theorems := [selectedRule.formula, crewriteRuleLemma, iffTWhenNil] }

private def axiomProof (goal : Formula) : Appeal := .node .axiom goal [] .none
private def forcedChildren : List Appeal := [axiomProof fy, axiomProof fx]

private def fields : PlanFields := ⟨[target], [], "SELECTED", [fy, fx]⟩

private def fast : RuleAppeal :=
  { conclusion := literal target, children := forcedChildren, worldIndex := 7, plan := .fast fields }

private def box : Hypbox := ⟨[], []⟩

private def record : Step :=
  ⟨⟨target, trueTerm, box⟩,
    .forcedRule box target trueTerm selectedRule [("Y", y), ("X", x)] [x, y, x]⟩

private def slow : RuleAppeal := { fast with plan := .slow fields [record] }

example : fast.sourceGuard ctx [world] = true := by decide
example : slow.sourceGuard ctx [world] = true := by decide
example : (ruleLevel [world]).check ctx fast = some (literal target) := by decide
example : (ruleLevel [world]).check ctx slow = some (literal target) := by decide

example : Level1.Derives ctx (literal target) :=
  ruleLevel_contract [world] (input := slow) (by
    change (ruleLevel [world]).check ctx slow = some (literal target)
    decide)

example : ({ fast with children := forcedChildren.reverse }).sourceGuard ctx [world] = false := by
  decide
example : ({ fast with plan := .fast { fields with forced := [fx, fy] } }).sourceGuard ctx [world] =
    false := by decide
example : (fast.sourceGuard ctx [{ world with forcingp := false }]) = false := by decide
private def missingTheory : RuleAppeal :=
  { fast with plan := .fast { fields with theoryName := "MISSING" } }
example : missingTheory.sourceGuard ctx [world] = false := by decide

private def wrongRecord : Step :=
  { record with
    trace := .forcedRule box target trueTerm selectedRule [("X", x), ("Y", y)] [x, y, x] }

example : ({ slow with plan := .slow fields [wrongRecord] }).sourceGuard ctx [world] = false := by
  decide

private def withoutCompilerFacts : Context :=
  { ctx with theorems := [selectedRule.formula] }
example : slow.sourceGuard withoutCompilerFacts [world] = true := by decide
example : (ruleLevel [world]).check withoutCompilerFacts slow = none := by decide

private def closedTruth : RuleAppeal :=
  { fast with conclusion := literal trueTerm, children := [],
              plan := .slow ⟨[trueTerm], [], "MISSING", []⟩ [ClosedStep.truth.record] }
example : (ruleLevel [world]).check ctx closedTruth = some (literal trueTerm) := by decide

example : (restoreForced [fx, fy, fx] forcedChildren).map (List.map Appeal.claim) =
    some [fx, fy, fx] := by decide

private def theoremLeaf (proof : Appeal) : Bool :=
  match proof with
  | .node .theorem _ _ _ => true
  | _ => false

example : ((PlanPremises.mk (some fx) [fx]).bind
    [axiomProof fx, .node .theorem fx [] .none]).map (fun p => p.forced.map theoremLeaf) =
      some [true] := by decide

example : atomicForcedClause fx = some [binary "EQUAL" (iffTrue x) trueTerm] := by decide

private def callerChildren (proofs : List Appeal) : Option (List Appeal) :=
  lowerAtomicForcedList ctx fields.forced proofs

example : (callerChildren [axiomProof compiledFy, axiomProof compiledFx]).map
    (List.map Appeal.claim) = some [fy, fx] := by decide
example : (callerChildren [axiomProof compiledFx, axiomProof compiledFy]).isNone = true := by decide

example : (do
    let children ← callerChildren [axiomProof compiledFy, axiomProof compiledFx]
    (ruleLevel [world]).check ctx { slow with children := children }) =
      some (literal target) := by decide

#print axioms Level10.keepLast_mem
#print axioms Level10.restoreForced_ok
#print axioms Level10.PlanPremises.bind_exact
#print axioms Level10.PlanPremises.bind_spec
#print axioms Level10.lowerAtomicForcedList_spec

end Silmaril.Milawa.Level10.ClosedTests
