module

public import Silmaril.Logic.Milawa.Level8.Inference.Defs

public section

namespace Silmaril.Milawa.Level8

open Inference

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

/-- The tag, ordered two-child shape and NIL extras of TRANSITIVITY are
represented by the constructor. Child trace validation is recursive work. -/
structure TransitivityStep where
  target : TraceHeader
  first : TraceHeader
  second : TraceHeader

def TransitivityStep.sourceGuard (step : TransitivityStep) (ctx : Context) : Bool :=
  step.target.atbl ctx && step.first.atbl ctx && step.second.atbl ctx &&
    (step.first.iffp == step.target.iffp) && (step.second.iffp == step.target.iffp) &&
    (step.first.box == step.target.box) && (step.second.box == step.target.box) &&
    (step.first.lhs == step.target.lhs) && (step.first.rhs == step.second.lhs) &&
    (step.second.rhs == step.target.rhs)

/-- The exact THEOREM-TRANSITIVITY-OF-IFF or THEOREM-TRANSITIVITY-OF-EQUAL
clause used by the two source builders. -/
def relationTransitivity (iffp : Bool) : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  ∼(relation iffp x y) ⋎ ∼(relation iffp y z) ⋎ relation iffp x z

def TransitivityStep.witness (step : TransitivityStep) (first second : Level1.Appeal) :
    Level1.Appeal :=
  let common := step.target.box.formula
  let mode := step.target.iffp
  let a := step.target.lhs
  let b := step.first.rhs
  let c := step.target.rhs
  let ab := relation mode a b
  let bc := relation mode b c
  let ac := relation mode a c
  let clause := theoremInstance (relationTransitivity mode) [("X", a), ("Y", b), ("Z", c)]
  let partialProof := consume common ab (∼bc ⋎ ac) false first (addHypbox common clause)
  consume common bc ac false second partialProof

/-- The tag, single-child tuple and NIL extras of WEAKENING are represented
by the constructor. The child must have an empty hypbox. -/
structure WeakeningStep where
  target : TraceHeader
  child : TraceHeader

def WeakeningStep.sourceGuard (step : WeakeningStep) (ctx : Context) : Bool :=
  step.target.atbl ctx && step.child.atbl ctx &&
    (step.child.box.left == []) && (step.child.box.right == []) &&
    (step.child.iffp == step.target.iffp) && (step.child.lhs == step.target.lhs) &&
    (step.child.rhs == step.target.rhs)

def WeakeningStep.witness (step : WeakeningStep) (child : Level1.Appeal) : Level1.Appeal :=
  addHypbox step.target.box.formula child

/-- The two constant endpoint arms of the contradiction builder. The
input proof is the checked, disjoined result of the EqTrace compiler. -/
inductive ConstantContradiction where
  | iffNilTruth (box : Hypbox)
  | equalUnequalQuotes (box : Hypbox) (lhs rhs : Object)

def ConstantContradiction.header : ConstantContradiction → TraceHeader
  | .iffNilTruth box => ⟨box, nilTerm, truthTerm, true⟩
  | .equalUnequalQuotes box lhs rhs => ⟨box, .quote lhs, .quote rhs, false⟩

def ConstantContradiction.sourceGuard (step : ConstantContradiction) (ctx : Context) : Bool :=
  step.header.box.atbl ctx && step.header.box.formula.isSome &&
    match step with
    | .iffNilTruth _ => true
    | .equalUnequalQuotes _ lhs rhs => lhs != rhs

/-- Source `RW.EQTRACE-CONTRADICTION-LEMMA1`. -/
def iffNilTruthContradiction : Formula := ∼(relation true nilTerm truthTerm)

def ConstantContradiction.requiredTheorem : ConstantContradiction → Formula
  | .iffNilTruth _ => iffNilTruthContradiction
  | .equalUnequalQuotes _ _ _ => notTOrNotNil

def ConstantContradiction.witness (step : ConstantContradiction) (relationProof : Level1.Appeal) :
    Option Level1.Appeal := do
  let goal ← step.header.box.formula
  let claim := relation step.header.iffp step.header.lhs step.header.rhs
  let refutation := match step with
    | .iffNilTruth _ => node .theorem iffNilTruthContradiction
    | .equalUnequalQuotes _ lhs rhs =>
      let comparison := binary "EQUAL" (.quote lhs) (.quote rhs)
      notTFromNil comparison (node .baseEval (.pequal comparison nilTerm))
  return consume none claim goal true refutation (commute goal claim relationProof)

end Silmaril.Milawa.Level8
