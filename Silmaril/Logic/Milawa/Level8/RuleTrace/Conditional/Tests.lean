module

import Silmaril.Logic.Milawa.Level8.RuleTrace.Conditional.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Level8 (Hypbox TraceHeader binary truthTerm under)
open Silmaril.Milawa.Level8.RuleTrace

private def varX : Term := .var "X"
private def varY : Term := .var "Y"
private def a : Term := .quote (.nat 1)
private def b : Term := .quote (.nat 2)
private def unary (name : String) (term : Term) : Term := .call name (.cons term .nil)
private def lambdaActual (term : Term) : Term := .lambda ["Y"] varY (.cons term .nil)

private def hypothesis (term : Term) : Hypothesis := ⟨term, .strong, true, 5⟩

private def rule (equiv : String) : Rule :=
  ⟨"DEMO", "REWRITE", [hypothesis varX, hypothesis varX, hypothesis (lambdaActual varY)],
    equiv, binary "F" varX varX, unary "G" varY, [], []⟩

private def stepOf (equiv : String) (mode : Bool) (box : Hypbox) : ConditionalStep :=
  let app : Application := ⟨⟨box, binary "F" a a, unary "G" b, mode⟩, rule equiv,
    [("X", a), ("X", b), ("Y", b), ("Y", a)]⟩
  ⟨app, [a, a, lambdaActual b].map (hypothesisHeader box)⟩

private def contextOf (step : ConditionalStep) : Context :=
  { arities := [("F", 2), ("G", 1), ("NOT", 1), ("EQUAL", 2), ("IFF", 2)]
    theorems := step.children.map TraceHeader.formula ++
      [step.app.rule.formula, hypothesisSchema, truthCases false, truthCases true, iffFromEqual] }

private def proofsOf (step : ConditionalStep) : List Level1.Appeal :=
  step.children.map fun child => .node .theorem child.formula [] .none

private def verifies (step : ConditionalStep) : Bool :=
  let ctx := contextOf step
  let proofs := proofsOf step
  step.sourceGuard ctx && step.outputGuard ctx && step.childrenGuard ctx proofs &&
    ((step.compile proofs >>= Level1.level.check ctx) == some step.app.target.formula)

private def emptyBox : Hypbox := ⟨[], []⟩
private def leftBox : Hypbox := ⟨[.var "H"], []⟩
private def rightBox : Hypbox := ⟨[], [.var "H"]⟩
private def splitBox : Hypbox := ⟨[.var "H"], [.var "J"]⟩
private def boxed : ConditionalStep := stepOf "EQUAL" true splitBox

example : verifies (stepOf "EQUAL" false emptyBox) = true := by decide
example : verifies (stepOf "EQUAL" false splitBox) = true := by decide
example : verifies boxed = true := by decide
example : verifies (stepOf "IFF" true emptyBox) = true := by decide
example : verifies (stepOf "IFF" true splitBox) = true := by decide

example : boxed.app.hypotheses = [a, a, lambdaActual b] := by decide
example : ∃ proof, boxed.compile (proofsOf boxed) = some proof ∧
    Level1.level.Accepts (contextOf boxed) proof boxed.app.target.formula := by
  have facts := (boxed.outputGuard_iff (contextOf boxed)).mp (by decide)
  exact boxed.compile_accepted (by decide) facts.2 facts.1
    ((boxed.childrenGuard_iff _ _).mp (by decide))

example : ((boxed.reconstruct (proofsOf boxed) >>= Level1.level.check (contextOf boxed)) ==
    some (under splitBox.formula boxed.app.nonNilClaim)) = true := by decide

example : ({boxed with children := boxed.children.reverse}).sourceGuard (contextOf boxed) =
    false := by decide
example : ({boxed with children := boxed.children.drop 1}).sourceGuard (contextOf boxed) =
    false := by decide
example : ({boxed with children := boxed.children.map fun (child : TraceHeader) => {child with rhs := a}}).sourceGuard
    (contextOf boxed) = false := by decide
example : ({boxed with children := boxed.children.map fun (child : TraceHeader) => {child with iffp := false}}).sourceGuard
    (contextOf boxed) = false := by decide
example : leftBox.formula = rightBox.formula := by decide
example : ({(stepOf "EQUAL" false leftBox) with children := (stepOf "EQUAL" false rightBox).children}).sourceGuard
    (contextOf boxed) = false := by decide

example : boxed.childrenGuard (contextOf boxed) (proofsOf boxed).reverse = false := by decide
example : boxed.childrenGuard (contextOf boxed) ((proofsOf boxed).drop 1) = false := by decide
example : (boxed.compile ((proofsOf boxed).drop 1)).isNone = true := by decide

private def theoremWithoutChildren : Context :=
  {contextOf boxed with theorems := [boxed.app.rule.formula, hypothesisSchema, truthCases false, iffFromEqual]}

example : boxed.sourceGuard theoremWithoutChildren = true := by decide
example : boxed.childrenGuard theoremWithoutChildren (proofsOf boxed) = false := by decide

private def missingHypothesisLemma : Context :=
  {contextOf boxed with theorems := (contextOf boxed).theorems.filter (· != hypothesisSchema)}

example : boxed.sourceGuard missingHypothesisLemma = true := by decide
example : boxed.outputGuard missingHypothesisLemma = false := by decide

private def emptyConditional : ConditionalStep :=
  ⟨{boxed.app with
      target := {boxed.app.target with iffp := false}
      rule := {boxed.app.rule with hyps := []}}, []⟩

private def emptyContext : Context :=
  { arities := [("F", 2), ("G", 1), ("EQUAL", 2)]
    theorems := [emptyConditional.app.rule.formula, truthCases false] }

example : emptyConditional.sourceGuard emptyContext = true := by decide
example : emptyConditional.outputGuard emptyContext = true := by decide
example : ((emptyConditional.compile [] >>= Level1.level.check emptyContext) ==
    some emptyConditional.app.target.formula) = true := by decide

#print axioms ConditionalStep.headers_match_iff
#print axioms ConditionalStep.sourceGuard_iff
#print axioms ConditionalStep.outputGuard_iff
#print axioms ConditionalStep.childrenGuard_iff
#print axioms ConditionalStep.reconstruct_accepted
#print axioms ConditionalStep.compile_accepted
