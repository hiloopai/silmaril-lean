module

import Silmaril.Logic.Milawa.Level9.Thms
import Silmaril.Logic.Milawa.Level10.Thms
import Silmaril.Logic.Milawa.World.Thms

namespace Silmaril.Milawa.WorldRewriteTests

open ClauseRewrite
open Level1 (Appeal)

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def identity (arg : Term) : Term := .lambda ["X"] (.var "X") (.cons arg .nil)

private def original : List Term := [identity a, b, identity c]
private def goal : Formula := .por (literal (identity a)) (.por (literal b) (literal (identity c)))
private def forward : Formula := .por (literal a) (.por (literal b) (literal c))
private def backward : Formula := .por (literal c) (.por (literal b) (literal a))

private def axiomLeaf (f : Formula) : Appeal := .node .axiom f [] .none

private def ctx : Context where
  axioms := [forward, backward, literal a]
  theorems := [substituteIntoNotPequal]

private def world : World := { index := 0, betaMode := "ONCE", urwn := 1, rlimit := 3 }

private def unconditional : Level9.RuleAppeal where
  conclusion := goal
  children := [axiomLeaf forward]
  original := original
  result := [a, b, c]
  worldIndex := 0
  theoryName := "DEFAULT"

private def fields : Level10.PlanFields := ⟨original, [c, b, a], "DEFAULT", []⟩

private def fast : Level10.RuleAppeal where
  conclusion := goal
  children := [axiomLeaf backward]
  worldIndex := 0
  plan := .fast fields

private def betaStep (lhs rhs : Term) (box : Hypbox) : Step :=
  let arg := Trace.fail box rhs rhs false
  let trace := Trace.transitivity box lhs rhs true
    (.lambdaEquivByArgs box lhs lhs true arg) (.betaReduction box lhs rhs true)
  ⟨⟨lhs, rhs, box⟩, trace⟩

private def steps : List Step :=
  [betaStep (identity c) c ⟨[], [b, a]⟩,
   ⟨⟨b, b, ⟨[identity c], [a]⟩⟩, .fail ⟨[identity c], [a]⟩ b b true⟩,
   betaStep (identity a) a ⟨[b, identity c], []⟩]

private def slow : Level10.RuleAppeal := { fast with plan := .slow fields steps }

example : Level9.rewrite world "DEFAULT" original = some [a, b, c] := by decide
example : Level10.rewrite world "DEFAULT" original = some ([c, b, a], steps) := by decide

example : (Level9.ruleLevel [world]).check ctx unconditional = some goal := by decide
example : (Level10.ruleLevel [world]).check ctx fast = some goal := by decide
example : (Level10.ruleLevel [world]).check ctx slow = some goal := by decide

private def single : Level10.RuleAppeal :=
  { fast with conclusion := literal (identity a), children := [axiomLeaf (literal a)],
              plan := .fast ⟨[identity a], [a], "DEFAULT", []⟩ }

example : (Level10.ruleLevel [world]).check ctx single = some (literal (identity a)) := by decide

-- These witnesses exercise a changed middle literal with nonempty left and right hypboxes.
private def middleGoal : Formula := .por (literal a) (.por (literal (identity b)) (literal c))

example : (Level9.ruleLevel [world]).check ctx
    { unconditional with original := [a, identity b, c], conclusion := middleGoal } =
      some middleGoal := by decide

example : (Level10.ruleLevel [world]).check ctx
    { fast with plan := .fast { fields with original := [a, identity b, c] },
                conclusion := middleGoal } = some middleGoal := by decide

example : Level1.Derives ctx goal :=
  Level9.ruleLevel_contract [world] (input := unconditional)
    (Level9.accepts_of_sourceGuard (by decide) (by decide) (by decide))

example : Level1.Derives ctx goal :=
  Level10.ruleLevel_contract [world] (input := slow)
    (Level10.accepts_of_sourceGuard (by decide) (by decide) (by decide))

example : !unconditional.sourceGuard ctx [] = true := by decide
example : !fast.sourceGuard ctx [] = true := by decide

private def shadow : World := { world with betaMode := "NIL" }
example : !unconditional.sourceGuard ctx [shadow, world] = true := by decide
example : !fast.sourceGuard ctx [shadow, world] = true := by decide
example : unconditional.sourceGuard ctx [world, shadow] = true := by decide
example : fast.sourceGuard ctx [world, shadow] = true := by decide

example : !unconditional.sourceGuard ctx [{ world with urwn := 0 }] = true := by decide
example : fast.sourceGuard ctx [{ world with urwn := 0 }] = true := by decide
example : !fast.sourceGuard ctx [{ world with assmNegative := true }] = true := by decide

example : !({ unconditional with children := [axiomLeaf backward] }).sourceGuard ctx [world] =
    true := by decide
example : !({ fast with children := [axiomLeaf forward] }).sourceGuard ctx [world] = true := by decide
private def wrongPrime : Level10.RuleAppeal :=
  { fast with
    plan := .fast { fields with prime := [a, b, c] }
    children := [axiomLeaf forward] }

private def spuriousForce : Level10.RuleAppeal :=
  { fast with
    plan := .fast { fields with forced := [forward] }
    children := [axiomLeaf backward, axiomLeaf forward] }

example : wrongPrime.sourceGuard ctx [world] = false := by decide
example : spuriousForce.sourceGuard ctx [world] = false := by decide
example : !({ slow with plan := .slow fields steps.reverse }).sourceGuard ctx [world] = true := by
  decide

private def fixtureWithoutTheorem : Context := { ctx with theorems := [] }
example : unconditional.sourceGuard fixtureWithoutTheorem [world] = true := by decide
example : fast.sourceGuard fixtureWithoutTheorem [world] = true := by decide
example : (Level9.ruleLevel [world]).check fixtureWithoutTheorem unconditional = none := by decide
example : (Level10.ruleLevel [world]).check fixtureWithoutTheorem fast = none := by decide

private def invalidChild : Level10.RuleAppeal :=
  { fast with children := [.node .theorem backward [] .none] }
example : invalidChild.sourceGuard ctx [world] = true := by decide
example : (Level10.ruleLevel [world]).check ctx invalidChild = none := by decide

private def fullBeta : World := { world with betaMode := "T" }

private def singleStep : Step := betaStep (identity a) a ⟨[], []⟩
private def extendedStep : Step :=
  { singleStep with
    trace := .transitivity ⟨[], []⟩ (identity a) a true singleStep.trace (.fail ⟨[], []⟩ a a true) }

example : Level10.rewrite fullBeta "DEFAULT" [identity a] = some ([a], [extendedStep]) := by decide
example : Level10.rewrite { fullBeta with rlimit := 0 } "DEFAULT" [identity a] =
    some ([a], [singleStep]) := by decide
example : !slow.sourceGuard ctx [fullBeta] = true := by decide

private def defn : Definition := ⟨"F", ["A"], a⟩
private def fnTerm : Term := .call "F" (.cons a .nil)
private def rule : WorldRule := ⟨"RULE", "INSIDE", "IFF", fnTerm, a⟩
private def theory : Theory := .node "F" .empty .empty [("INSIDE", [rule])]
private def theoremClause : Formula := literal (.call "IFF" (.cons fnTerm (.cons a .nil)))

private def worldWithTheory : World :=
  { world with definitions := [defn], theories := [("DEFAULT", theory), ("DEFAULT", .empty)],
               allRules := [rule] }

private def ctxWithTheory : Context :=
  { ctx with axioms := defn.equation :: ctx.axioms, arities := [("F", 1), ("IFF", 2)],
             theorems := theoremClause :: ctx.theorems }

example : (worldWithTheory.control "DEFAULT").theory = theory := by rfl
example : (worldWithTheory.control "MISSING").theory = .empty := by rfl
example : (Level9.ruleLevel [worldWithTheory]).check ctxWithTheory unconditional = some goal := by
  decide
example : (Level10.ruleLevel [worldWithTheory]).check ctxWithTheory slow = some goal := by decide
example : !fast.sourceGuard { ctxWithTheory with axioms := ctx.axioms } [worldWithTheory] = true := by
  decide
example : !fast.sourceGuard { ctxWithTheory with theorems := ctx.theorems } [worldWithTheory] =
    true := by decide
example : !fast.sourceGuard { ctxWithTheory with arities := [("F", 2), ("IFF", 2)] }
    [worldWithTheory] = true := by decide

#print axioms World.find_first
#print axioms World.resolve_iff
#print axioms ClauseRewrite.advance_ok
#print axioms ClauseRewrite.rewind_ok
#print axioms ClauseRewrite.stateGoal_start
#print axioms ClauseRewrite.stateGoal_next
#print axioms ClauseRewrite.rewindSteps_ok
#print axioms ClauseRewrite.variableBeta_ok
#print axioms ClauseRewrite.checkWitness_iff
#print axioms ClauseRewrite.checkedResult_iff
#print axioms Level9.compile_rewrite
#print axioms Level9.accepts_iff
#print axioms Level9.accepts_of_sourceGuard
#print axioms Level9.ruleLevel_refines
#print axioms Level9.ruleLevel_contract
#print axioms Level9.source_guard_of_accepts
#print axioms Level10.rewrite_chain
#print axioms Level10.compile_rewrite
#print axioms Level10.accepts_iff
#print axioms Level10.accepts_of_sourceGuard
#print axioms Level10.ruleLevel_refines
#print axioms Level10.ruleLevel_contract
#print axioms Level10.source_guard_of_accepts

end Silmaril.Milawa.WorldRewriteTests
