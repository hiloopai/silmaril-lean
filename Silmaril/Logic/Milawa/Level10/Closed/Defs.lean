module

public import Silmaril.Logic.Milawa.Level10.Plan.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10

open ClauseRewrite
open Level1 (Appeal)

def trueTerm : Term := .quote .truth

def iffTrue (term : Term) : Term := binary "IFF" term trueTerm

def forcedFormula (term : Term) : Formula := .pequal (iffTrue term) trueTerm

inductive ClosedStep where
  | truth
  | forced (rule : Rule) (sigma : Substitution) (hypotheses : List Term)

def ClosedStep.occurrences : ClosedStep → List Formula
  | .truth => []
  | .forced _ _ hyps => hyps.map forcedFormula

def ClosedStep.record : ClosedStep → Step
  | .truth => ⟨⟨trueTerm, trueTerm, ⟨[], []⟩⟩, .fail ⟨[], []⟩ trueTerm trueTerm true⟩
  | .forced rule sigma hyps =>
    let box : Hypbox := ⟨[], []⟩
    ⟨⟨rule.lhs, trueTerm, box⟩, .forcedRule box rule.lhs trueTerm rule sigma hyps⟩

def variableNames : List Term → Option (List String)
  | [] => some []
  | .var name :: remaining => (name :: ·) <$> variableNames remaining
  | _ => none

/-- A singleton outside-in IFF rule returning quoted T. The target agrees
with its variable pattern. With zero backchain limit, each non-ground
hypothesis reaches the variable urewrite followed by FORCE branch. -/
def forcedClose (world : World) (theoryName : String) (term : Term) : Option ClosedStep := do
  let .call name args := term | none
  let .node leading _ _ buckets := world.theory theoryName | none
  let [rule] ← buckets.lookup "OUTSIDE" | none
  let names ← variableNames args.toList
  let hypotheses := rule.hyps.map Hypothesis.term
  let hypNames ← variableNames hypotheses
  if name != "IF" && name != "NOT" && leading == name && !names.isEmpty &&
      decide names.Nodup && !hypNames.isEmpty && hypNames.all names.contains &&
      world.forcingp && world.blimit == 0 && world.rlimit == 0 &&
      rule.equiv == "IFF" && rule.lhs == term && rule.rhs == trueTerm &&
      rule.restrictions.isEmpty && rule.criticalHyps.isEmpty &&
      rule.hyps.all (fun hyp => hyp.forceMode != .never) then
    -- PATMATCH visits actuals from left to right and conses each binding.
    some (.forced rule (names.reverse.map fun n => (n, .var n)) hypotheses)
  else none

/-- The closed singleton cases are quoted T and an outside-in rule whose
successful forced hypotheses lead to the obvious quoted T result. -/
def closeSingleton (world : World) (theoryName : String) (term : Term) : Option ClosedStep :=
  if term == trueTerm then some .truth else forcedClose world theoryName term

def RuleAppeal.sourceClosed (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option ClosedStep := do
  if input.method != "RW.CREWRITE-CLAUSE-PLAN-COMPILER" then none else
    let world ← World.resolve ctx input.worldIndex worlds
    let fields := input.plan.fields
    let [term] := fields.original | none
    let closed ← closeSingleton world fields.theoryName term
    let premises := PlanPremises.fromOccurrences [] closed.occurrences
    if assumptionsDisabled world && termAtbl ctx term && fields.prime.isEmpty &&
        fields.forced == premises.forced && input.plan.recordMatches [closed.record] &&
        input.conclusion == literal term && input.children.map Appeal.claim == premises.formulas then
      some closed
    else none

/-- The exact RW.CREWRITE-RULE-LEMMA clause. -/
def crewriteRuleLemma : Formula :=
  let x := Term.var "X"
  .por (.pnot (forcedFormula x)) (.pequal (.call "NOT" (.cons x .nil)) (.quote .nil))

/-- The exact THEOREM-IFF-T-WHEN-NIL clause. -/
def iffTWhenNil : Formula :=
  let x := Term.var "X"
  .por (literal x) (.pequal (iffTrue x) (.quote .nil))

def forceHypothesis (hyp : Term) (proof : Appeal) : Appeal :=
  let claim := Formula.pequal (.call "NOT" (.cons hyp .nil)) (.quote .nil)
  let implication := instantiate [("X", hyp)] (.node .theorem crewriteRuleLemma [] .none)
  contract claim (cut claim claim (expandRight claim proof) implication)

def dischargeHyps (ruleProof : Appeal) :
    List Term → List Appeal → Option Appeal
  | [], [] => some ruleProof
  | hyp :: hyps, proof :: proofs => do
    let .por _ rest := ruleProof.claim | none
    let next := cut rest rest (expandRight rest (forceHypothesis hyp proof)) ruleProof
    dischargeHyps (contract rest next) hyps proofs
  | _, _ => none

/-- Compile the exact theorem clause with the proofs restored to source
hypothesis order. For this self-pattern the substitution is the identity. -/
def ClosedStep.compile (closed : ClosedStep) (forced : List Appeal) : Option Appeal := do
  match closed with
  | .truth => some (.node .axiom (literal trueTerm) [] .none)
  | .forced rule sigma hypotheses =>
    let theoremProof := instantiate sigma (.node .theorem rule.formula [] .none)
    let proof ← dischargeHyps theoremProof hypotheses forced
    let goal := literal rule.lhs
    let fails := Formula.pequal (iffTrue rule.lhs) (.quote .nil)
    let implication := instantiate [("X", rule.lhs)] (.node .theorem iffTWhenNil [] .none)
    return contract goal (cut goal goal (commute goal fails implication) (expandRight goal proof))

def RuleAppeal.closedCandidate (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option Appeal := do
  let closed ← input.sourceClosed ctx worlds
  let premises := PlanPremises.fromOccurrences [] closed.occurrences
  let proofs ← premises.bind input.children
  let restored ← restoreForced closed.occurrences proofs.forced
  closed.compile restored

end Silmaril.Milawa.Level10
