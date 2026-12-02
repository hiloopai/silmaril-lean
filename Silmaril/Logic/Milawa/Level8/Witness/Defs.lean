module

public import Silmaril.Logic.Milawa.Level8.TraceStep.Defs
public import Silmaril.Logic.Milawa.Level8.Ground.Thms

public section

namespace Silmaril.Milawa.Level8

open Level1 (Appeal Method)

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

open Inference

private def disjoinedContraction (p a : Formula) (proof : Appeal) : Appeal :=
  let proof := commute (p ⋎ a) a (assoc p a a proof)
  let proof := assoc p a (p ⋎ a) (expand p proof)
  contract (p ⋎ a) proof

private def swapRight (p a b : Formula) (proof : Appeal) : Appeal :=
  let proof := assoc p a b proof
  let proof := expand a proof
  let proof := assoc a (p ⋎ a) b proof
  let proof := commute (a ⋎ (p ⋎ a)) b proof
  let proof := assoc b a (p ⋎ a) proof
  let proof := assoc (b ⋎ a) p a proof
  let proof := commute ((b ⋎ a) ⋎ p) a proof
  let proof := expand b proof
  let proof := assoc b a ((b ⋎ a) ⋎ p) proof
  let proof := assoc (b ⋎ a) (b ⋎ a) p proof
  disjoinedContraction p (b ⋎ a) (commute ((b ⋎ a) ⋎ (b ⋎ a)) p proof)

private def x : Term := .var "X"
private def iffTerm : Term → Term → Term := binary "IFF"
private def iffTruth : Term → Term → Formula := relation true

/-- Exact theorem clauses used by the pinned literal-substitution builder. -/
def iffTWhenNotNil : Formula := .pequal x nilTerm ⋎ iffTruth x truthTerm
def iffTWhenNil : Formula := literal x ⋎ .pequal (iffTerm x truthTerm) nilTerm
def transitivityOfIff : Formula := relationTransitivity true

private def notNilFromT (common : Option Formula) (term : Term) (proof : Appeal) : Appeal :=
  let rule := theoremInstance notTOrNotNil [("X", term)]
  consume common (.pequal term truthTerm) (literal term) false proof (addHypbox common rule)

/-- The ordinary and common-disjunct versions of the source's IFF substitution
recipe, reduced to Level 1 appeals with exact theorem leaves. -/
private def substituteIff (common : Option Formula) (lhs rhs : Term)
    (rhsProof relationProof : Appeal) : Appeal :=
  let rhsIff := iffTruth rhs truthTerm
  let lhsIff := iffTruth lhs truthTerm
  let iffImp := theoremInstance iffTWhenNotNil [("X", rhs)]
  let rhsIffProof := consume common (.pequal rhs nilTerm) rhsIff true rhsProof
    (addHypbox common iffImp)
  let trans := theoremInstance transitivityOfIff [("X", lhs), ("Y", rhs), ("Z", truthTerm)]
  let result := consume common (iffTruth lhs rhs) (∼rhsIff ⋎ lhsIff) false relationProof
    (addHypbox common trans)
  let lhsIffProof := consume common rhsIff lhsIff false rhsIffProof result
  let lhsNonNil := notNilFromT common (iffTerm lhs truthTerm) lhsIffProof
  let reverseRule := theoremInstance iffTWhenNil [("X", lhs)]
  let nilIff := Formula.pequal (iffTerm lhs truthTerm) nilTerm
  consume common nilIff (literal lhs) true lhsNonNil
    (addHypbox common (commute (literal lhs) nilIff reverseRule))

mutual
  def Trace.compile (ctx : Context) (forced : List Appeal) : Trace → Option Appeal
    | .leaf h .force => forced.find? fun proof => proof.claim == h.formula
    | .leaf h .fail => some (failWitness h)
    | .leaf h .beta => some (betaWitness h)
    | .transitivity h first second => do
      let lhs ← first.compile ctx forced
      let rhs ← second.compile ctx forced
      return (TransitivityStep.mk h first.header second.header).witness lhs rhs
    | .weakening h child => do
      let premise ← child.compile ctx forced
      return (WeakeningStep.mk h child.header).witness premise
    | .specialIf h branch condition selected => do
      let test ← condition.compile ctx forced
      let result ← selected.compile ctx forced
      return ifWitness h branch condition.header selected.header test result
    | .not h child _ => do
      let premise ← child.compile ctx forced
      return notWitness h child.header premise
    | .negativeIf h arg => some (negativeIfWitness h arg)
    | .assumptions h extras => (assumptionsRecipe h extras).map EqTrace.Recipe.appeal
    | .ground h depth => Ground.reduce ctx ⟨h, depth⟩
    | .unconditionalRule app => some app.compileUnconditional
    | .conditionalRule app children => do
      let proofs ← Trace.compileList ctx forced children
      (conditionalRuleStep app children).compile proofs
    | .unconditionalIfSame h term yes no => do
      let yesProof ← yes.compile ctx forced
      let noProof ← no.compile ctx forced
      (rewriteIfStep h (.reflexive term) yes no).compile ctx none yesProof noProof
    | .rewriteIf h kind test yes no => do
      let testProof ← test.compile ctx forced
      let yesProof ← yes.compile ctx forced
      let noProof ← no.compile ctx forced
      (rewriteIfStep h (.rewritten kind test.header) yes no).compile ctx (some testProof) yesProof noProof
    | .congruence h kind children => do
      let proofs ← Trace.compileList ctx forced children
      (congruenceStep h kind children).witness proofs

  def Trace.compileList (ctx : Context) (forced : List Appeal) : List Trace → Option (List Appeal)
    | [] => some []
    | child :: rest => do
      let proof ← child.compile ctx forced
      let proofs ← Trace.compileList ctx forced rest
      return proof :: proofs
end

private def obviousWitness (term : Term) : Appeal :=
  match term with
  | .quote value =>
    if value = .truth then node .axiom (literal truthTerm) else quoteNonNil value
  | .call "IFF" _ =>
    notNilFromT none term (theoremInstance reflexivityOfIff [("X", nilTerm)])
  | .call "NOT" _ =>
    let reduced := ifTerm nilTerm nilTerm truthTerm
    let unfolded := axiomInstance definitionOfNot [("X", nilTerm)]
    let evaluated := node .baseEval (.pequal reduced truthTerm)
    notNilFromT none term (transitivePequal none term reduced truthTerm unfolded evaluated)
  | _ => notNilFromT none term (node .baseEval (.pequal term truthTerm))

/-- Compile the recursive contradiction and retain its exact hypbox recipe. -/
def ccstepRefutation (box : Hypbox) (trace : EqTrace.Tree) :
    Option ((goal : Formula) × EqTrace.Recipe goal) := do
  let related ← EqTrace.compileTree box trace
  EqTrace.refuteRelation box trace.ends related

/-- The rule inputs of the selected refutation. The CCStep expansion uses
the original term whose arity was checked by the source guard. -/
def CcStepContradictionFacts (ctx : Context) (box : Hypbox) (trace : EqTrace.Tree) : Prop :=
  ∀ {goal : Formula} (recipe : EqTrace.Recipe goal),
    ccstepRefutation box trace = some ⟨goal, recipe⟩ → recipe.inputsOk ctx = true

def expandContradiction (term : Term) (box : Hypbox) (hypbox : Appeal) : Appeal :=
  let lit := literal term
  let expanded := expand lit hypbox
  match clause box.left, clause box.right with
  | some left, some right => assoc lit left right expanded
  | _, _ => expanded

def contradictionWitness (term : Term) (box : Hypbox) (trace : EqTrace.Tree) :
    Option Appeal := do
  let ⟨_, recipe⟩ ← ccstepRefutation box trace
  return expandContradiction term box recipe.appeal

private def deriveOriginal (step : CcStep) (proof : Appeal) : Appeal :=
  let lit := literal step.term
  match clause step.box.left, clause step.box.right with
  | some left, some right => assoc lit left right (commute (left ⋎ right) lit proof)
  | some p, none | none, some p => commute p lit proof
  | none, none => proof

private def regroupResidual (box : Hypbox) (rhs : Formula) (proof : Appeal) : Appeal :=
  match clause box.left, clause box.right with
  | some left, some right => assoc left right rhs (swapRight left rhs right proof)
  | none, some right => commute rhs right proof
  | _, none => proof

private def ccstepWitness (ctx : Context) (step : CcStep) (residual : Option Appeal)
    (forced : List Appeal) : Option Appeal := do
  match step.evidence with
  | .contradiction trace => contradictionWitness step.term step.box trace
  | .rewrite trace =>
    let common := step.box.formula
    let rhs := literal trace.header.rhs
    let relationProof ← trace.compile ctx forced
    let rhsCandidate := if obvious trace.header.rhs then
      some (addHypbox common (obviousWitness trace.header.rhs))
    else
      residual.map (regroupResidual step.box rhs)
    let rhsProof ← rhsCandidate
    return deriveOriginal step (substituteIff common trace.header.lhs trace.header.rhs rhsProof relationProof)

private def foldSteps (ctx : Context) (forced : List Appeal) (proof : Appeal) : List CcStep → Option Appeal
  | [] => some proof
  | step :: rest => do
    let next ← ccstepWitness ctx step (some proof) forced
    foldSteps ctx forced next rest

def RuleAppeal.candidate (input : RuleAppeal) (ctx : Context) : Option Appeal := do
  if !input.sourceGuard ctx then none else
    match input.payload with
    | .compileTrace trace => trace.compile ctx input.children
    | .ccsteps [] => none
    | .ccsteps (first :: rest) =>
      let (residual, forced) := (ccstepPremises first rest).split input.children
      let proof ← ccstepWitness ctx first residual forced
      foldSteps ctx forced proof rest

/-- Child proofs and the generated, exact-root Level 1 witness are checked in
the same context. The source guard and witness construction remain separate. -/
def RuleAppeal.lower (input : RuleAppeal) (ctx : Context) : Option Appeal := do
  if !Level1.Appeal.checkForest ctx input.children then none else
    let witness ← input.candidate ctx
    if witness.claim == input.conclusion && witness.checkTree ctx then some witness else none

/-- The source CCStep checker requires a nonempty list in builder order.
Its children are ordered by `ccstepPremises`. -/
def ccstepsAppeal (first : CcStep) (rest : List CcStep) (children : List Appeal) : RuleAppeal :=
  ⟨"RW.CCSTEP-LIST-BLDR", (rest.getLast?.getD first).originalGoal, children,
    .ccsteps (first :: rest)⟩

/-- Execute the local CCStep adapter and return its checked Level 1 appeal. -/
def compileCcsteps (ctx : Context) (first : CcStep) (rest : List CcStep)
    (children : List Appeal) : Option Appeal :=
  (ccstepsAppeal first rest children).lower ctx

/-- Exact theorem requirements of the ordinary literal-substitution recipe. -/
structure LiteralSubstitutionFacts (ctx : Context) : Prop where
  iffTWhenNotNil : iffTWhenNotNil ∈ ctx.theorems
  iffTWhenNil : iffTWhenNil ∈ ctx.theorems
  transitivity : transitivityOfIff ∈ ctx.theorems
  notTOrNotNil : notTOrNotNil ∈ ctx.theorems

/-- Memberships for the selected quoted literal proof. -/
def QuotedFacts (ctx : Context) (value : Object) : Prop :=
  if value = .truth then literal truthTerm ∈ ctx.axioms
  else equalWhenSame ∈ ctx.axioms ∧ notTOrNotNil ∈ ctx.theorems

/-- Context facts for the sufficient rewrite-only slice of the CCStep builder.
An obvious RHS in this slice must be a quoted object. -/
def CcStep.rewriteFacts (ctx : Context) (step : CcStep) : Prop :=
  match step.evidence with
  | .rewrite trace =>
    trace.contextFacts ctx ∧ LiteralSubstitutionFacts ctx ∧
      (obvious trace.header.rhs = true →
        ∃ value, trace.header.rhs = .quote value ∧ QuotedFacts ctx value)
  | .contradiction _ => False

def ruleLevel : Level RuleAppeal where
  check ctx input := (input.lower ctx).map Level1.Appeal.claim

end Silmaril.Milawa.Level8
