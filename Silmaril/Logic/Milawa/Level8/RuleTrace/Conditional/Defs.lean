module

public import Silmaril.Logic.Milawa.Level8.RuleTrace.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8.RuleTrace

open Inference
open Level1 (Appeal)
local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

/-- CREWRITE-RULE's decoded parent and ordered immediate child headers.
The type supplies the method and two-element extras tuple. -/
structure ConditionalStep where
  app : Application
  children : List TraceHeader
  deriving Repr

def hypothesisHeader (box : Hypbox) (term : Term) : TraceHeader :=
  ⟨box, term, truthTerm, true⟩

def ConditionalStep.expectedChildren (step : ConditionalStep) : List TraceHeader :=
  step.app.hypotheses.map (hypothesisHeader step.app.target.box)

/-- Matching the complete headers checks the source hypbox, mode, ordered
instantiated LHSs and quoted T RHSs. The recursive compiler checks descendants. -/
def ConditionalStep.sourceGuard (step : ConditionalStep) (ctx : Context) : Bool :=
  step.app.sourceGuard ctx && (step.children == step.expectedChildren) &&
    step.children.all (·.atbl ctx)

/-- Exact source RW.CREWRITE-RULE-LEMMA. -/
def hypothesisSchema : Formula :=
  let x := Term.var "X"
  ∼(relation true x truthTerm) ⋎ .pequal (notTerm x) nilTerm

def ConditionalStep.HypothesisFacts (step : ConditionalStep) (ctx : Context) : Prop :=
  step.app.hypotheses ≠ [] →
    ctx.hasArity "IFF" 2 = true ∧ ctx.hasArity "NOT" 1 = true ∧ hypothesisSchema ∈ ctx.theorems

def ConditionalStep.outputGuard (step : ConditionalStep) (ctx : Context) : Bool :=
  step.app.outputGuard ctx &&
    (step.app.hypotheses.isEmpty ||
      (ctx.hasArity "IFF" 2 && ctx.hasArity "NOT" 1 && ctx.theorems.contains hypothesisSchema))

def ConditionalStep.OrderedChildren (step : ConditionalStep) (ctx : Context) (proofs : List Appeal) : Prop :=
  proofs.map Appeal.claim = step.children.map TraceHeader.formula ∧
    Appeal.checkForest ctx proofs = true

def ConditionalStep.childrenGuard (step : ConditionalStep) (ctx : Context) (proofs : List Appeal) : Bool :=
  (proofs.map Appeal.claim == step.children.map TraceHeader.formula) &&
    Appeal.checkForest ctx proofs

def hypothesisWitness (common : Option Formula) (term : Term) (proof : Appeal) : Appeal :=
  let rule := theoremInstance hypothesisSchema [("X", term)]
  consume common (relation true term truthTerm) (.pequal (notTerm term) nilTerm)
    false proof (addHypbox common rule)

/-- Discharge the instantiated rule's negative literals in hypothesis order
under the exact common disjunct. Repeated hypotheses retain their positions. -/
def dischargeHypotheses (common : Option Formula) (result : Formula) (ruleProof : Appeal) :
    List Term → List Appeal → Option Appeal
  | [], [] => some ruleProof
  | hyp :: hyps, proof :: proofs =>
    let premise := Formula.pequal (notTerm hyp) nilTerm
    let next := consume common premise (ruleClause hyps result) false
      (hypothesisWitness common hyp proof) ruleProof
    dischargeHypotheses common result next hyps proofs
  | _, _ => none

def ConditionalStep.reconstruct (step : ConditionalStep) (proofs : List Appeal) : Option Appeal :=
  let common := step.app.target.box.formula
  let ruleProof := addHypbox common (theoremInstance step.app.rule.formula step.app.sigma)
  dischargeHypotheses common step.app.nonNilClaim ruleProof step.app.hypotheses proofs

def ConditionalStep.compile (step : ConditionalStep) (proofs : List Appeal) : Option Appeal :=
  (step.reconstruct proofs).map step.app.finish

end Silmaril.Milawa.Level8.RuleTrace
