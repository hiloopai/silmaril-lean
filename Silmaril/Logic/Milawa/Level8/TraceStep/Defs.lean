module

public import Silmaril.Logic.Milawa.Level8.Inference.Defs
public import Silmaril.Logic.Milawa.Level8.EqTrace.Assumptions
public import Silmaril.Logic.Milawa.Level8.Congruence.Defs
public import Silmaril.Logic.Milawa.Level8.Ground.Defs
public import Silmaril.Logic.Milawa.Level8.RuleTrace.Conditional.Defs
public import Silmaril.Logic.Milawa.Level8.RewriteIf.Defs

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
    transitivityMatches step.target step.first step.second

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
  step.target.atbl ctx && step.child.atbl ctx && weakeningMatches step.target step.child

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

/-- Fixed arities in the source recursive trace builder and public wrapper. -/
structure TraceArities (ctx : Context) : Prop where
  equal : ctx.hasArity "EQUAL" 2 = true
  iff : ctx.hasArity "IFF" 2 = true
  ite : ctx.hasArity "IF" 3 = true
  not : ctx.hasArity "NOT" 1 = true

/-- THEOREM-REFLEXIVITY-OF-IFF or THEOREM-REFLEXIVITY-OF-EQUAL. -/
def relationReflexivity (iffp : Bool) : Formula :=
  relation iffp (.var "X") (.var "X")

def failWitness (h : TraceHeader) : Level1.Appeal :=
  addHypbox h.box.formula (theoremInstance (relationReflexivity h.iffp) [("X", h.lhs)])

def betaWitness (h : TraceHeader) : Level1.Appeal :=
  let proof := node .betaReduction (.pequal h.lhs h.rhs)
  addHypbox h.box.formula (relationFromPequal none h.iffp h.lhs h.rhs proof)

/-- The four RW.THEOREM-IFF-IMPLIES-{EQUAL,IFF}-IF-SPECIALCASE-{NIL,T}
clauses, with the truthy-constant side condition in source order. -/
def ifSpecialcaseSchema (iffp truthy : Bool) : Formula :=
  let x1 := Term.var "X1"
  let x2 := Term.var "X2"
  let y1 := Term.var "Y1"
  let y2 := Term.var "Y2"
  let z1 := Term.var "Z1"
  let z2 := Term.var "Z2"
  let lhs := ifTerm x1 y1 z1
  if truthy then
    ∼(relation true x1 x2) ⋎ .pequal x2 nilTerm ⋎ ∼(relation iffp y1 y2) ⋎ relation iffp lhs y2
  else
    ∼(relation true x1 nilTerm) ⋎ ∼(relation iffp z1 z2) ⋎ relation iffp lhs z2

@[expose] def IfBranch.truthy : IfBranch → Bool
  | .nil _ => false
  | .truth _ _ => true

@[expose] def IfBranch.facts (ctx : Context) (iffp : Bool) (branch : IfBranch) : Prop :=
  ifSpecialcaseSchema iffp branch.truthy ∈ ctx.theorems ∧
    (branch.truthy = true → equalWhenSame ∈ ctx.axioms ∧ notTOrNotNil ∈ ctx.theorems)

def ifWitness (h : TraceHeader) (branch : IfBranch) (condition selected : TraceHeader)
    (test result : Level1.Appeal) : Level1.Appeal :=
  let common := h.box.formula
  let arg := condition.lhs
  let selectedRelation := relation h.iffp selected.lhs selected.rhs
  let target := relation h.iffp (branch.lhs arg selected.lhs) selected.rhs
  let rest := ∼selectedRelation ⋎ target
  let ready := match branch with
    | .nil unselected =>
      let rule := theoremInstance (ifSpecialcaseSchema h.iffp false)
        [("X1", arg), ("Y1", unselected), ("Z1", selected.lhs), ("Z2", selected.rhs)]
      consume common (relation true arg nilTerm) rest false test (addHypbox common rule)
    | .truth unselected value =>
      let quoted := Term.quote value
      let isNil := Formula.pequal quoted nilTerm
      let rule := theoremInstance (ifSpecialcaseSchema h.iffp true)
        [("X1", arg), ("X2", quoted), ("Y1", selected.lhs), ("Y2", selected.rhs), ("Z1", unselected)]
      let afterTest := consume common (relation true arg quoted) (isNil ⋎ rest) false test
        (addHypbox common rule)
      consume common isNil rest true (addHypbox common (quoteNonNil value)) afterTest
  consume common selectedRelation target false result ready

/-- Pinned RW.COMPILE-NOT-LEMMA1, THEOREM-NOT-WHEN-NIL, and
THEOREM-NOT-WHEN-NOT-NIL. -/
def notCongruence : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  ∼(relation true x y) ⋎ .pequal (notTerm x) (notTerm y)

def notWhenNil : Formula :=
  let x := Term.var "X"
  literal x ⋎ .pequal (notTerm x) truthTerm

def notWhenNotNil : Formula :=
  let x := Term.var "X"
  .pequal x nilTerm ⋎ .pequal (notTerm x) nilTerm

def NotFacts (ctx : Context) (iffp : Bool) (arg : Term) : Prop :=
  conversionFact ctx iffp ∧ notCongruence ∈ ctx.theorems ∧
    (arg = truthTerm → notWhenNotNil ∈ ctx.theorems ∧ literal truthTerm ∈ ctx.axioms ∧
      transitivityOfPequal ∈ ctx.theorems) ∧
    (arg = nilTerm → notWhenNil ∈ ctx.theorems ∧ pequalReflexivity ∈ ctx.axioms ∧
      transitivityOfPequal ∈ ctx.theorems)

def notWitness (h child : TraceHeader) (premise : Level1.Appeal) : Level1.Appeal :=
  let common := h.box.formula
  let x := child.lhs
  let y := child.rhs
  let rule := theoremInstance notCongruence [("X", x), ("Y", y)]
  let related := consume common (relation true x y) (.pequal (notTerm x) (notTerm y))
    false premise (addHypbox common rule)
  let proof :=
    if y = truthTerm then
      let tNotNil := node .axiom (literal truthTerm)
      let tCase := consume none (.pequal truthTerm nilTerm) (.pequal (notTerm truthTerm) nilTerm)
        true tNotNil (theoremInstance notWhenNotNil [("X", truthTerm)])
      transitivePequal common (notTerm x) (notTerm truthTerm) nilTerm related (addHypbox common tCase)
    else if y = nilTerm then
      let nilRefl := axiomInstance pequalReflexivity [("X", nilTerm)]
      let nilCase := consume none (.pequal nilTerm nilTerm) (.pequal (notTerm nilTerm) truthTerm)
        false nilRefl (theoremInstance notWhenNil [("X", nilTerm)])
      transitivePequal common (notTerm x) (notTerm nilTerm) truthTerm related (addHypbox common nilCase)
    else related
  relationFromPequal common h.iffp (notTerm x) (notResult y) proof

def NegativeIfFacts (ctx : Context) (iffp : Bool) : Prop :=
  conversionFact ctx iffp ∧ definitionOfNot ∈ ctx.axioms ∧ pequalCommutativity ∈ ctx.theorems

def negativeIfWitness (h : TraceHeader) (arg : Term) : Level1.Appeal :=
  let lhs := ifTerm arg nilTerm truthTerm
  let rhs := notTerm arg
  let eq := commutePequal rhs lhs (axiomInstance definitionOfNot [("X", arg)])
  addHypbox h.box.formula (relationFromPequal none h.iffp lhs rhs eq)

mutual
  /-- Rule-specific context requirements of the selected typed recipe.
  The source wrapper's full obligation closure is a separate condition. -/
  @[expose] def Trace.contextFacts (ctx : Context) : Trace → Prop
    | .leaf h .fail => relationReflexivity h.iffp ∈ ctx.theorems
    | .leaf h .beta => conversionFact ctx h.iffp
    | .leaf _ .force => True
    | .transitivity h first second =>
      relationTransitivity h.iffp ∈ ctx.theorems ∧ first.contextFacts ctx ∧ second.contextFacts ctx
    | .weakening _ child => child.contextFacts ctx
    | .specialIf h branch condition selected =>
      branch.facts ctx h.iffp ∧ condition.contextFacts ctx ∧ selected.contextFacts ctx
    | .not h child _ => NotFacts ctx h.iffp child.header.rhs ∧ child.contextFacts ctx
    | .negativeIf h _ => NegativeIfFacts ctx h.iffp
    | .assumptions h extras => AssumptionsFacts ctx h extras
    | .ground _ _ => Ground.ProofFacts ctx
    | .unconditionalRule app => app.OutputFacts ctx
    | .conditionalRule app children =>
      app.OutputFacts ctx ∧ (conditionalRuleStep app children).HypothesisFacts ctx ∧
        Trace.contextFactsList ctx children
    | .unconditionalIfSame h term yes no =>
      (rewriteIfStep h (.reflexive term) yes no).Facts ctx ∧ yes.contextFacts ctx ∧ no.contextFacts ctx
    | .rewriteIf h kind test yes no =>
      (rewriteIfStep h (.rewritten kind test.header) yes no).Facts ctx ∧
        test.contextFacts ctx ∧ yes.contextFacts ctx ∧ no.contextFacts ctx
    | .congruence h kind children =>
      (congruenceStep h kind children).BuilderFacts ctx ∧ Trace.contextFactsList ctx children

  @[expose] def Trace.contextFactsList (ctx : Context) : List Trace → Prop
    | [] => True
    | child :: rest => child.contextFacts ctx ∧ Trace.contextFactsList ctx rest
end

end Silmaril.Milawa.Level8
