module

public import Silmaril.Logic.Milawa.Level8.TraceStep.Defs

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
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def iffTerm : Term → Term → Term := binary "IFF"
private def equalTerm : Term → Term → Term := binary "EQUAL"
private def iffTruth : Term → Term → Formula := relation true

/-- Exact theorem clauses used by the pinned literal-substitution builder. -/
def iffTWhenNotNil : Formula := .pequal x nilTerm ⋎ iffTruth x truthTerm
def iffTWhenNil : Formula := literal x ⋎ .pequal (iffTerm x truthTerm) nilTerm
def transitivityOfIff : Formula := relationTransitivity true

def iffFromPequal : Formula := ∼(.pequal x y) ⋎ iffTruth x y
def reflexivityOfIff : Formula := iffTruth x x
def transitivityOfPequal : Formula := ∼(.pequal x y) ⋎ ∼(.pequal y z) ⋎ .pequal x z
def equalWhenSame : Formula := ∼(.pequal x y) ⋎ relation false x y
def definitionOfNot : Formula :=
  .pequal (.call "NOT" (.cons x .nil)) (.call "IF" (.cons x (.cons nilTerm (.cons truthTerm .nil))))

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

private def relationFromPequal (iffp : Bool) (lhs rhs : Term) (proof : Appeal) : Appeal :=
  let substitution := [("X", lhs), ("Y", rhs)]
  let rule := if iffp then theoremInstance iffFromPequal substitution
              else axiomInstance equalWhenSame substitution
  consume none (.pequal lhs rhs) (relation iffp lhs rhs) false proof rule

private def traceWitness (trace : Trace) (forced : List Appeal) : Option Appeal :=
  match trace.method with
  | "FORCE" => forced.find? fun proof => proof.claim == trace.formula
  | "FAIL" =>
    let proof := if trace.iffp then theoremInstance reflexivityOfIff [("X", trace.lhs)]
      else relationFromPequal false trace.lhs trace.rhs
        (axiomInstance (.pequal x x) [("X", trace.lhs)])
    some (addHypbox trace.box.formula proof)
  | "BETA-REDUCTION" =>
    let proof := node .betaReduction (.pequal trace.lhs trace.rhs)
    some (addHypbox trace.box.formula (relationFromPequal trace.iffp trace.lhs trace.rhs proof))
  | _ => none

private def obviousWitness (term : Term) : Appeal :=
  match term with
  | .quote _ =>
    if term = truthTerm then node .axiom (literal truthTerm) else
      let comparison := equalTerm term nilTerm
      let evaluated := node .baseEval (.pequal comparison nilTerm)
      let rule := axiomInstance equalWhenSame [("X", term), ("Y", nilTerm)]
      consume none (.pequal comparison truthTerm) (literal term) true
        (notTFromNil comparison evaluated)
        (commute (literal term) (.pequal comparison truthTerm) rule)
  | .call "IFF" _ =>
    notNilFromT none term (theoremInstance reflexivityOfIff [("X", nilTerm)])
  | .call "NOT" _ =>
    let reduced := Term.call "IF" (.cons nilTerm (.cons nilTerm (.cons truthTerm .nil)))
    let unfolded := axiomInstance definitionOfNot [("X", nilTerm)]
    let evaluated := node .baseEval (.pequal reduced truthTerm)
    let trans := theoremInstance transitivityOfPequal [("X", term), ("Y", reduced), ("Z", truthTerm)]
    let last := consume none (.pequal term reduced)
      (∼(.pequal reduced truthTerm) ⋎ .pequal term truthTerm) false unfolded trans
    notNilFromT none term (consume none (.pequal reduced truthTerm) (.pequal term truthTerm)
      false evaluated last)
  | _ => notNilFromT none term (node .baseEval (.pequal term truthTerm))

private def negativeHypothesisWitness : List Term → Option Appeal
  | [] => none
  | first :: rest =>
    if negativeNil first then
      let proof := obviousWitness first
      match clause rest with
      | none => some proof
      | some suffix => some (expandRight suffix proof)
    else (negativeHypothesisWitness rest).map (expand (literal first))

private def contradictionWitness (box : Hypbox) : Option Appeal :=
  match negativeHypothesisWitness box.left with
  | some left =>
    some (match clause box.right with
      | none => left
      | some right => expandRight right left)
  | none =>
    (negativeHypothesisWitness box.right).map (addHypbox (clause box.left))

private def deriveOriginal (step : CcStep) (proof : Appeal) : Appeal :=
  let lit := literal step.term
  match clause step.box.left, clause step.box.right with
  | some left, some right => assoc lit left right (commute (left ⋎ right) lit proof)
  | some p, none | none, some p => commute p lit proof
  | none, none => proof

private def ccstepWitness (step : CcStep) (residual : Option Appeal)
    (forced : List Appeal) : Option Appeal := do
  match step.evidence with
  | .contradiction _ =>
    let hypbox ← contradictionWitness step.box
    let expanded := expand (literal step.term) hypbox
    return match clause step.box.left, clause step.box.right with
      | some left, some right => assoc (literal step.term) left right expanded
      | _, _ => expanded
  | .rewrite trace =>
    let common := step.box.formula
    let rhs := literal trace.rhs
    let relationProof ← traceWitness trace forced
    let rhsProof ← if obvious trace.rhs then
      some (addHypbox common (obviousWitness trace.rhs))
    else
      residual.map fun proof =>
        match clause step.box.left, clause step.box.right with
        | some left, some right => assoc left right rhs (swapRight left rhs right proof)
        | none, some right => commute rhs right proof
        | _, none => proof
    return deriveOriginal step (substituteIff common trace.lhs trace.rhs rhsProof relationProof)

private def foldSteps (forced : List Appeal) (proof : Appeal) : List CcStep → Option Appeal
  | [] => some proof
  | step :: rest => do
    let next ← ccstepWitness step (some proof) forced
    foldSteps forced next rest

def RuleAppeal.candidate (input : RuleAppeal) (ctx : Context) : Option Appeal := do
  if !input.sourceGuard ctx then none else
    match input.payload with
    | .compileTrace trace => traceWitness trace input.children
    | .ccsteps [] => none
    | .ccsteps (first :: rest) =>
      let (residual, forced) := if first.residualGoal.isSome then
        (input.children.head?, input.children.drop 1)
      else (none, input.children)
      let proof ← ccstepWitness first residual forced
      foldSteps forced proof rest

/-- Child proofs and the generated, exact-root Level 1 witness are checked in
the same context. The source guard and witness construction remain separate. -/
def RuleAppeal.lower (input : RuleAppeal) (ctx : Context) : Option Appeal := do
  if !Level1.Appeal.checkForest ctx input.children then none else
    let witness ← input.candidate ctx
    if witness.claim == input.conclusion && witness.checkTree ctx then some witness else none

def ruleLevel : Level RuleAppeal where
  check ctx input := (input.lower ctx).map Level1.Appeal.claim

end Silmaril.Milawa.Level8
