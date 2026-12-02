module

import Silmaril.Logic.Milawa.Level8.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import all Silmaril.Logic.Milawa.Level8.Witness.Defs

namespace Silmaril.Milawa.Level8

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def a : Term := .var "A"
private def b : Term := .var "B"
private def original : Term := .var "R"
private def zero : Term := .quote (.nat 0)

private def facts : Context where
  arities := [("EQUAL", 2), ("IFF", 2), ("IF", 3), ("NOT", 1)]
  axioms := [EqTrace.pequalReflexivity, EqTrace.notDefinition, EqTrace.equalWhenDiff]
  theorems := [EqTrace.notWhenNil, EqTrace.notTruthOrNotNil, EqTrace.pequalTransitivity,
    EqTrace.pequalCommutativity, EqTrace.iffTruthWhenNotNil, iffNilTruthContradiction,
    EqTrace.relationNilOrTruth false, EqTrace.relationNilOrTruth true, EqTrace.relationSymmetry true,
    EqTrace.iffFromEqual, EqTrace.relationTransitivity true,
    EqTrace.standardization .equalLeft, EqTrace.notUnequal, EqTrace.iffNotNil]

private def leaf (method : EqTrace.Method) (lhs rhs : Term) (mode : Bool) : EqTrace.Tree :=
  .node method ⟨lhs, rhs, mode⟩ []

private def nhyp (name : String) (lhs rhs : Term) : Term :=
  notTerm (binary name lhs rhs)

private def input (first : CcStep) (rest : List CcStep := [])
    (children : List Level1.Appeal := []) : RuleAppeal :=
  ⟨"RW.CCSTEP-LIST-BLDR", (rest.getLast?.getD first).originalGoal, children,
    .ccsteps (first :: rest)⟩

private def close (box : Hypbox) (trace : EqTrace.Tree) : CcStep :=
  ⟨original, box, .contradiction trace⟩

private def constantIff : CcStep :=
  close ⟨[], [notTerm nilTerm, b]⟩ (leaf .negativeIff nilTerm truthTerm true)

private def constantEqual : CcStep :=
  close ⟨[zero], []⟩ (leaf .secondary zero nilTerm false)

private def equalCtx : Context where
  arities := [("EQUAL", 2)]
  axioms := [EqTrace.equalWhenSame]
  theorems := [EqTrace.notTruthOrNotNil]

private def complementEqualRhs : Term := binary "EQUAL" nilTerm a
private def complementEqualHyp : Term := nhyp "EQUAL" a complementEqualRhs
private def complementEqual : CcStep :=
  close ⟨[b, complementEqualHyp], [a]⟩ (leaf .primary a complementEqualRhs false)

private def complementIffRhs : Term := ifTerm a nilTerm truthTerm
private def complementIffLeft : Term := nhyp "EQUAL" a b
private def complementIffRight : Term := nhyp "IFF" b complementIffRhs
private def complementIff : CcStep :=
  close ⟨[complementIffLeft], [complementIffRight]⟩
    (.node .trans1 ⟨a, complementIffRhs, true⟩
      [leaf .primary a b false, leaf .directIff b complementIffRhs true])

example : ruleLevel.check facts (input constantIff) =
    some (.por (literal original) (.por (literal (notTerm nilTerm)) (literal b))) := by decide

example : ruleLevel.check equalCtx (input constantEqual) =
    some (.por (literal original) (literal zero)) := by decide

example : ruleLevel.check facts (input complementEqual) =
    some (.por (.por (literal original) (.por (literal b) (literal complementEqualHyp)))
      (literal a)) := by decide

example : ruleLevel.check facts (input complementIff) =
    some (.por (.por (literal original) (literal complementIffLeft)) (literal complementIffRight)) :=
  by decide

example : Level1.Derives facts complementIff.originalGoal :=
  ruleLevel_contract (by
    change ruleLevel.check facts (input complementIff) = some complementIff.originalGoal
    decide)

private def noComplementFact : Context :=
  { facts with theorems := facts.theorems.filter (· != EqTrace.notUnequal) }

example : (input complementEqual).sourceGuard noComplementFact = true := by decide
example : ((input complementEqual).lower noComplementFact).isNone = true := by decide

example : (close ⟨[complementIffLeft], []⟩ (leaf .primary a b false)).guard facts =
    false := by decide

example : (close ⟨[], []⟩ (leaf .negativeIff nilTerm truthTerm true)).guard facts =
    false := by decide

example : (input constantIff [] [.node .theorem constantIff.originalGoal [] .none]).sourceGuard
    facts = false := by decide

private def earlier : CcStep :=
  let term := Term.lambda ["X"] (.var "X") (.cons original .nil)
  ⟨term, constantIff.box, .rewrite (.leaf ⟨constantIff.box, term, original, true⟩ .beta)⟩

private def listCtx : Context :=
  { facts with
    theorems := [iffTWhenNotNil, iffTWhenNil, transitivityOfIff, iffFromPequal] ++ facts.theorems }

example : earlier.residualGoal = some constantIff.originalGoal := by decide

example : ruleLevel.check listCtx (input constantIff [earlier]) = some earlier.originalGoal :=
  by decide

example : (input earlier [constantIff]).sourceGuard listCtx = false := by decide

#print axioms ccstep_contradiction_guard_iff
#print axioms ccstep_contradiction_witness
#print axioms ccstep_contradiction_lower
#print axioms ruleLevel_refines
#print axioms ruleLevel_contract

end Silmaril.Milawa.Level8
