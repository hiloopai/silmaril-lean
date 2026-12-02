module

public import Silmaril.Logic.Milawa.Level10.Open.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10

open ClauseRewrite
open Level1 (Appeal)

def trueTerm : Term := .quote .truth

def iffTrue (term : Term) : Term := binary "IFF" term trueTerm

def iffHolds (lhs rhs : Term) : Formula := .pequal (binary "IFF" lhs rhs) trueTerm

def forcedFormula (term : Term) : Formula := iffHolds term trueTerm

structure ForcedRule where
  rule : Rule
  sigma : Substitution
  hypotheses : List Term

def ForcedRule.record (chosen : ForcedRule) : Step :=
  let box : Hypbox := ⟨[], []⟩
  let rule := chosen.rule
  ⟨⟨rule.lhs, rule.rhs, box⟩, .forcedRule box rule.lhs rule.rhs rule chosen.sigma chosen.hypotheses⟩

inductive SpecialPlan where
  | truth (box : Hypbox) (prior : List Step)
  | forced (chosen : ForcedRule)

def SpecialPlan.prime : SpecialPlan → List Term
  | .truth .. => []
  | .forced chosen => if chosen.rule.rhs == trueTerm then [] else [chosen.rule.rhs]

def SpecialPlan.occurrences : SpecialPlan → List Formula
  | .truth .. => []
  | .forced chosen => chosen.hypotheses.map forcedFormula

def SpecialPlan.premises (computed : SpecialPlan) : PlanPremises :=
  PlanPremises.fromOccurrences computed.prime computed.occurrences

def truthRecord (box : Hypbox) : Step :=
  ⟨⟨trueTerm, trueTerm, box⟩, .fail box trueTerm trueTerm true⟩

def SpecialPlan.records : SpecialPlan → List Step
  | .truth box prior => truthRecord box :: prior
  | .forced chosen => [chosen.record]

def variableNames : List Term → Option (List String)
  | [] => some []
  | .var name :: remaining => (name :: ·) <$> variableNames remaining
  | _ => none

/-- The singleton outside-in IFF branch for an exact variable self-pattern.
With zero backchain limit each non-ground hypothesis reaches the variable
urewrite followed by FORCE branch. -/
def selectForcedRule (world : World) (theoryName : String) (term : Term) : Option ForcedRule := do
  let .call name args := term | none
  let .node leading _ _ buckets := world.theory theoryName | none
  let [rule] ← buckets.lookup "OUTSIDE" | none
  let names ← variableNames args.toList
  let hypotheses := rule.hyps.map Hypothesis.term
  let hypNames ← variableNames hypotheses
  let supportedRhs := match rule.rhs with
    | .var name => names.contains name
    | rhs => rhs == trueTerm
  if name != "IF" && name != "NOT" && leading == name && !names.isEmpty &&
      decide names.Nodup && !hypNames.isEmpty && hypNames.all names.contains &&
      world.forcingp && world.blimit == 0 && world.rlimit == 0 &&
      rule.equiv == "IFF" && rule.lhs == term && supportedRhs &&
      rule.restrictions.isEmpty && rule.criticalHyps.isEmpty &&
      rule.hyps.all (fun hyp => hyp.forceMode != .never) then
    -- PATMATCH visits actuals from left to right and conses each binding.
    some ⟨rule, names.reverse.map fun n => (n, .var n), hypotheses⟩
  else none

def forcedRuleStep (world : World) (theoryName : String) (term : Term) : Option SpecialPlan :=
  .forced <$> selectForcedRule world theoryName term

/-- Run ordinary variable/beta steps up to the first quoted T, keeping each
source hypbox and the reverse step accumulator. -/
def scanToTruth (world : World) : List Term → List Term → List Step → Option SpecialPlan
  | [], _, _ => none
  | lhs :: todo, done, steps => do
    let box : Hypbox := ⟨todo, done⟩
    if lhs == trueTerm then some (.truth box steps) else
      let step ← takeStep world.betamode world.rlimit lhs box
      scanToTruth world todo (step.rhs :: done) (step :: steps)

def specialPlan (world : World) (theoryName : String) (original : List Term) : Option SpecialPlan :=
  match original with
  | [term] => (forcedRuleStep world theoryName term).orElse (fun _ => scanToTruth world original [] [])
  | _ => scanToTruth world original [] []

def RuleAppeal.sourceSpecial (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option SpecialPlan := do
  if input.method != "RW.CREWRITE-CLAUSE-PLAN-COMPILER" then none else
    let world ← World.resolve ctx input.worldIndex worlds
    let fields := input.plan.fields
    let root ← clause fields.original
    let computed ← specialPlan world fields.theoryName fields.original
    let premises := computed.premises
    if assumptionsDisabled world && fields.original.all (termAtbl ctx) &&
        fields.prime == computed.prime && fields.forced == premises.forced &&
        input.plan.recordMatches computed.records &&
        input.conclusion == root && input.children.map Appeal.claim == premises.formulas then
      some computed
    else none

/-- The exact RW.CREWRITE-RULE-LEMMA clause. -/
def crewriteRuleLemma : Formula :=
  let x := Term.var "X"
  .por (.pnot (forcedFormula x)) (.pequal (.call "NOT" (.cons x .nil)) (.quote .nil))

/-- The exact THEOREM-IFF-T-WHEN-NIL clause. -/
def iffTWhenNil : Formula :=
  let x := Term.var "X"
  .por (literal x) (.pequal (iffTrue x) (.quote .nil))

def iffTWhenNotNil : Formula :=
  let x := Term.var "X"
  .por (.pequal x (.quote .nil)) (forcedFormula x)

def iffNilOrT : Formula :=
  let term := binary "IFF" (.var "X") (.var "Y")
  .por (.pequal term (.quote .nil)) (.pequal term trueTerm)

def transitivityOfIff : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  .por (.pnot (iffHolds x y)) (.por (.pnot (iffHolds y z)) (iffHolds x z))

def notTOrNotNil : Formula :=
  let x := Term.var "X"
  .por (.pnot (.pequal x trueTerm)) (literal x)

def applyPositive (claim : Formula) (fact implication : Appeal) : Appeal :=
  contract claim (cut claim claim (expandRight claim fact) implication)

def applyNegative (claim : Formula) (fact implication : Appeal) : Appeal :=
  contract claim (cut claim claim implication (expandRight claim fact))

def theoremInstance (schema : Formula) (sigma : Substitution) : Appeal :=
  instantiate sigma (.node .theorem schema [] .none)

def forceHypothesis (hyp : Term) (proof : Appeal) : Appeal :=
  let claim := Formula.pequal (.call "NOT" (.cons hyp .nil)) (.quote .nil)
  applyPositive claim proof (theoremInstance crewriteRuleLemma [("X", hyp)])

def dischargeHyps (ruleProof : Appeal) :
    List Term → List Appeal → Option Appeal
  | [], [] => some ruleProof
  | hyp :: hyps, proof :: proofs => do
    let .por _ rest := ruleProof.claim | none
    dischargeHyps (applyPositive rest (forceHypothesis hyp proof) ruleProof) hyps proofs
  | _, _ => none

def literalFromIffT (lhs : Term) (nonnull : Appeal) : Appeal :=
  let fails := Formula.pequal (iffTrue lhs) (.quote .nil)
  let implication := theoremInstance iffTWhenNil [("X", lhs)]
  applyNegative (literal lhs) nonnull (commute (literal lhs) fails implication)

/-- From an IFF result and a proof of its right literal, recover the
original literal with exact source theorem instances. -/
def substituteIffLiteral (lhs rhs : Term) (relation residual : Appeal) : Appeal :=
  let lhsRhs := applyNegative (iffHolds lhs rhs) relation
    (theoremInstance iffNilOrT [("X", lhs), ("Y", rhs)])
  let rhsT := applyNegative (forcedFormula rhs) residual
    (theoremInstance iffTWhenNotNil [("X", rhs)])
  let trans := theoremInstance transitivityOfIff [("X", lhs), ("Y", rhs), ("Z", trueTerm)]
  let lhsT := applyPositive (forcedFormula lhs) rhsT
    (applyPositive (.por (.pnot (forcedFormula rhs)) (forcedFormula lhs)) lhsRhs trans)
  let nonnull := applyPositive (literal (iffTrue lhs)) lhsT
    (theoremInstance notTOrNotNil [("X", iffTrue lhs)])
  literalFromIffT lhs nonnull

def addRightClause (terms : List Term) (proof : Appeal) : Appeal :=
  (clause terms).elim proof (fun goal => expandRight goal proof)

/-- The truth case starts from the terminal goal and unwinds its checked
prefix. The rule case uses the restored forced proofs in hypothesis order. -/
def SpecialPlan.compile (computed : SpecialPlan) (residual : Option Appeal)
    (forced : List Appeal) : Option Appeal := do
  match computed with
  | .truth box prior =>
    let proof := Appeal.node .axiom (literal trueTerm) [] .none
    let terminal := addRightClause box.right (addRightClause box.left proof)
    rewindSteps terminal (prior.map Step.toTransition)
  | .forced chosen =>
    let rule := chosen.rule
    let theoremProof := theoremInstance rule.formula chosen.sigma
    let relation ← dischargeHyps theoremProof chosen.hypotheses forced
    return match residual with
      | none => literalFromIffT rule.lhs relation
      | some proof => substituteIffLiteral rule.lhs rule.rhs relation proof

def RuleAppeal.specialCandidate (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option Appeal := do
  let computed ← input.sourceSpecial ctx worlds
  let proofs ← computed.premises.bind input.children
  let restored ← restoreForced computed.occurrences proofs.forced
  computed.compile proofs.residual restored

end Silmaril.Milawa.Level10
