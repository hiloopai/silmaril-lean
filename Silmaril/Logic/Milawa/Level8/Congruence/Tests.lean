module

import Silmaril.Logic.Milawa.Level8.Congruence.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Level8
open Silmaril.Milawa.Level8.Congruence

private def emptyBox : Hypbox := ⟨[], []⟩
private def splitBox : Hypbox := ⟨[.var "H"], [.var "J"]⟩

private def arguments (box : Hypbox) : List TraceHeader :=
  [⟨box, .var "A", .var "B", false⟩, ⟨box, .var "C", .quote .truth, false⟩]

private def stepFor (head : Head) (box : Hypbox) (mode : Bool)
    (children : List TraceHeader) : Step :=
  let lhs := head.apply (Arguments.ofList (children.map TraceHeader.lhs))
  let rhs := head.apply (Arguments.ofList (children.map TraceHeader.rhs))
  ⟨head.kind, ⟨box, lhs, rhs, mode⟩, children, .nil⟩

private def named (box : Hypbox) (mode : Bool) : Step :=
  stepFor (.named "F") box mode (arguments box)

/-- The nested body binds its own X. Its actual uses the outer Y, and the
second argument to G uses the outer X. -/
private def body : Term :=
  .call "G" (Arguments.ofList [
    .lambda ["X"] (.call "G" (Arguments.ofList [.var "X", .quote .nil])) (.cons (.var "Y") .nil),
    .var "X"])

private def appliedLambda (box : Hypbox) (mode : Bool) : Step :=
  stepFor (.lambda ["X", "Y"] body) box mode (arguments box)

private def namedZero (box : Hypbox) (mode : Bool) : Step :=
  stepFor (.named "ZERO") box mode []

private def lambdaZero (box : Hypbox) (mode : Bool) : Step :=
  stepFor (.lambda [] (.quote .truth)) box mode []

private def ctx : Context :=
  { arities := [("F", 2), ("G", 2), ("ZERO", 0), ("EQUAL", 2), ("IFF", 2)]
    axioms := [Congruence.equalWhenSame, equalWhenDiff, reflexivity]
    theorems := [Inference.notTOrNotNil, iffFromEqual, pequalSymmetry, pequalTransitivity] }

private def withChildren (step : Step) : Context :=
  { ctx with theorems := step.children.map TraceHeader.formula ++ ctx.theorems }

private def childAppeals (step : Step) : List Level1.Appeal :=
  step.children.map fun child => .node .theorem child.formula [] .none

private def checks (context : Context) (step : Step) : Bool :=
  (step.reduce context (childAppeals step) >>= Level1.level.check context) == some step.target.formula

example : checks (withChildren (named emptyBox false)) (named emptyBox false) = true := by decide
example : checks (withChildren (named splitBox true)) (named splitBox true) = true := by decide

example : checks (withChildren (appliedLambda emptyBox true)) (appliedLambda emptyBox true) = true := by decide
example : checks (withChildren (appliedLambda splitBox false)) (appliedLambda splitBox false) = true := by decide

private def zeroCtx : Context :=
  { arities := [("ZERO", 0), ("EQUAL", 2)], axioms := [Congruence.equalWhenSame] }

example : checks zeroCtx (namedZero splitBox false) = true := by decide
example : checks ctx (namedZero emptyBox true) = true := by decide
example : checks ctx (lambdaZero emptyBox false) = true := by decide
example : checks ctx (lambdaZero splitBox true) = true := by decide

private def namedStep : Step := named splitBox true
private def lambdaStep : Step := appliedLambda splitBox false

example : Level1.Derives (withChildren namedStep) namedStep.target.formula :=
  namedStep.derives (proofs := childAppeals namedStep) (by decide) (by decide)

example : ({namedStep with extras := .truth}).recognizes = false := by decide
example : ({namedStep with kind := .lambdaEquivByArgs}).recognizes = false := by decide
example : ({namedStep with children := namedStep.children.reverse}).recognizes = false := by decide
example : ({namedStep with children := []}).recognizes = false := by decide
example : ({namedStep with target := {namedStep.target with
    rhs := .call "G" namedStep.rightArgs}}).recognizes = false := by decide

private def iffChildren : List TraceHeader :=
  (arguments splitBox).map fun child => {child with iffp := true}

example : ({namedStep with children := iffChildren}).recognizes = false := by decide

-- Moving a single hypothesis across the box leaves the formula identical.
private def leftBox : Hypbox := ⟨[.var "H"], []⟩
private def rightBox : Hypbox := ⟨[], [.var "H"]⟩
example : leftBox.formula = rightBox.formula := by decide
example : ({(named leftBox false) with children := arguments rightBox}).recognizes = false := by decide

example : namedStep.childrenGuard (withChildren namedStep)
    (childAppeals namedStep).reverse = false := by decide
example : namedStep.childrenGuard (withChildren namedStep)
    (childAppeals namedStep ++ childAppeals namedStep) = false := by decide
example : namedStep.childrenGuard ctx (childAppeals namedStep) = false := by decide
example : (namedStep.reduce (withChildren namedStep) (childAppeals namedStep).reverse).isNone = true := by decide

example : namedStep.sourceGuard {ctx with arities := ("F", 1) :: ctx.arities} = false := by decide
example : namedStep.reductionGuard {ctx with arities := ("EQUAL", 1) :: ctx.arities} = false := by decide
example : namedStep.reductionGuard {ctx with arities := ("IFF", 1) :: ctx.arities} = false := by decide

example : ({lambdaStep with target := {lambdaStep.target with
    rhs := .lambda ["Y", "X"] body lambdaStep.rightArgs}}).recognizes = false := by decide
example : ({lambdaStep with target := {lambdaStep.target with
    rhs := .lambda ["X", "Y"] (.var "X") lambdaStep.rightArgs}}).recognizes = false := by decide
example : (stepFor (.lambda ["X"] (.var "X")) splitBox false lambdaStep.children).recognizes = true := by decide
example : (stepFor (.lambda ["X"] (.var "X")) splitBox false lambdaStep.children).sourceGuard ctx =
    false := by decide
example : (stepFor (.lambda ["X", "X"] (.var "X")) splitBox false lambdaStep.children).sourceGuard ctx =
    false := by decide
example : (stepFor (.lambda ["X", "Y"] (.var "FREE")) splitBox false lambdaStep.children).sourceGuard ctx =
    false := by decide
example : lambdaStep.sourceGuard {ctx with arities := ("G", 1) :: ctx.arities} = false := by decide

example : namedStep.sourceGuard {ctx with theorems := []} = true := by decide
example : namedStep.reductionGuard {ctx with theorems := [Inference.notTOrNotNil]} = false := by decide
example : namedStep.reductionGuard {ctx with axioms := [Congruence.equalWhenSame]} = false := by decide
example : lambdaStep.reductionGuard {ctx with theorems := [Inference.notTOrNotNil, pequalSymmetry]} =
    false := by decide

#print axioms Step.recognizes_iff
#print axioms Step.sourceGuard_iff
#print axioms Step.reductionGuard_iff
#print axioms Step.childrenGuard_iff
#print axioms Step.source_arities
#print axioms Step.witness_accepted
#print axioms Step.reduce_spec
#print axioms Step.reduce_accepted
#print axioms Step.derives
