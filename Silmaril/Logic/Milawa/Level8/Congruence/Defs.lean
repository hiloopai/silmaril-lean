module

public import Silmaril.Logic.Milawa.Level8.Inference.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8.Congruence

open Inference
open Level1 (Appeal)

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

inductive Kind where
  | equivByArgs
  | lambdaEquivByArgs
  deriving DecidableEq, Repr

/-- The shared function name or the identical lambda formals and body. -/
inductive Head where
  | named (name : String)
  | lambda (formals : List String) (body : Term)
  deriving DecidableEq, Repr

def Head.apply : Head → Arguments → Term
  | .named name => .call name
  | .lambda formals body => .lambda formals body

def Head.kind : Head → Kind
  | .named _ => .equivByArgs
  | .lambda .. => .lambdaEquivByArgs

def Kind.head? : Kind → Term → Option Head
  | .equivByArgs, .call name _ => some (.named name)
  | .lambdaEquivByArgs, .lambda formals body _ => some (.lambda formals body)
  | _, _ => none

/-- The immediate typed fields read by the two source congruence recognizers. -/
structure Step where
  kind : Kind
  target : TraceHeader
  children : List TraceHeader
  extras : Object := .nil
  deriving Repr

def Step.leftArgs (step : Step) : Arguments :=
  Arguments.ofList (step.children.map TraceHeader.lhs)

def Step.rightArgs (step : Step) : Arguments :=
  Arguments.ofList (step.children.map TraceHeader.rhs)

def Step.recognizes (step : Step) : Bool :=
  (step.extras == .nil) &&
    step.children.all (fun child => !child.iffp && (child.box == step.target.box)) &&
    match step.kind.head? step.target.lhs with
    | none => false
    | some head =>
      (step.target.lhs == head.apply step.leftArgs) &&
        (step.target.rhs == head.apply step.rightArgs)

/-- The source recognizer field equations on typed immediate headers. -/
def Step.FieldsMatch (step : Step) : Prop :=
  step.extras = .nil ∧
    (∀ child ∈ step.children, child.iffp = false ∧ child.box = step.target.box) ∧
    ∃ head : Head, head.kind = step.kind ∧ step.target.lhs = head.apply step.leftArgs ∧
      step.target.rhs = head.apply step.rightArgs

/-- Local source field conditions, including the immediately available
trace syntax and arity checks. -/
def Step.sourceGuard (step : Step) (ctx : Context) : Bool :=
  step.recognizes && step.target.atbl ctx && step.children.all (·.atbl ctx)

/-- Pinned source AXIOM-REFLEXIVITY. -/
def reflexivity : Formula := .pequal (.var "X") (.var "X")

/-- Pinned source AXIOM-EQUAL-WHEN-DIFF, with its original disjunct order. -/
def equalWhenDiff : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  .pequal x y ⋎ .pequal (binary "EQUAL" x y) nilTerm

/-- Pinned source AXIOM-EQUAL-WHEN-SAME. -/
def equalWhenSame : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  ∼(.pequal x y) ⋎ relation false x y

/-- Pinned source THEOREM-IFF-FROM-EQUAL. -/
def iffFromEqual : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  ∼(relation false x y) ⋎ relation true x y

/-- Pinned source THEOREM-COMMUTATIVITY-OF-PEQUAL. -/
def pequalSymmetry : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  ∼(.pequal x y) ⋎ .pequal y x

/-- Pinned source THEOREM-TRANSITIVITY-OF-PEQUAL. -/
def pequalTransitivity : Formula :=
  let x := Term.var "X"
  let y := Term.var "Y"
  let z := Term.var "Z"
  ∼(.pequal x y) ⋎ ∼(.pequal y z) ⋎ .pequal x z

/-- Context facts used by the Level 1 recipe, by step kind and result mode. -/
def Step.Requirements (step : Step) (ctx : Context) : Prop :=
  ctx.hasArity "EQUAL" 2 = true ∧ equalWhenSame ∈ ctx.axioms ∧
    (step.children ≠ [] → equalWhenDiff ∈ ctx.axioms ∧ notTOrNotNil ∈ ctx.theorems) ∧
    (step.target.iffp = true → ctx.hasArity "IFF" 2 = true ∧ iffFromEqual ∈ ctx.theorems) ∧
    (step.kind = .lambdaEquivByArgs →
      reflexivity ∈ ctx.axioms ∧ pequalSymmetry ∈ ctx.theorems ∧ pequalTransitivity ∈ ctx.theorems)

/-- Exact formula memberships for this Level 1 recipe. The source recognizers
impose only the trace field comparisons in `Step.recognizes`. -/
def Step.reductionGuard (step : Step) (ctx : Context) : Bool :=
  step.sourceGuard ctx && ctx.hasArity "EQUAL" 2 &&
    decide (equalWhenSame ∈ ctx.axioms) &&
    (step.children.isEmpty ||
      (decide (equalWhenDiff ∈ ctx.axioms) && decide (notTOrNotNil ∈ ctx.theorems))) &&
    (!step.target.iffp || (ctx.hasArity "IFF" 2 && decide (iffFromEqual ∈ ctx.theorems))) &&
    match step.kind with
    | .equivByArgs => true
    | .lambdaEquivByArgs =>
      decide (reflexivity ∈ ctx.axioms) &&
        decide (pequalSymmetry ∈ ctx.theorems) && decide (pequalTransitivity ∈ ctx.theorems)

/-- Checked inputs have exactly the source child formulas in source order. -/
def Step.OrderedChildren (step : Step) (ctx : Context) (proofs : List Appeal) : Prop :=
  proofs.map Appeal.claim = step.children.map TraceHeader.formula ∧
    Appeal.checkForest ctx proofs = true

def Step.childrenGuard (step : Step) (ctx : Context) (proofs : List Appeal) : Bool :=
  (proofs.map Appeal.claim == step.children.map TraceHeader.formula) &&
    Appeal.checkForest ctx proofs

/-- A PEQUAL witness under the common disjunct, with its endpoints explicit. -/
structure Equality where
  lhs : Term
  rhs : Term
  proof : Appeal

abbrev Bindings := List (String × Equality)

def Bindings.substitution (side : Equality → Term) (bindings : Bindings) : Substitution :=
  bindings.map fun (name, equality) => (name, side equality)

def Equality.leftArgs (pairs : List Equality) : Arguments :=
  Arguments.ofList (pairs.map Equality.lhs)

def Equality.rightArgs (pairs : List Equality) : Arguments :=
  Arguments.ofList (pairs.map Equality.rhs)

def pequalFromEqual (common : Option Formula) (a b : Term) (proof : Appeal) : Appeal :=
  let comparison := binary "EQUAL" a b
  let notNil := literal comparison
  let isNil := Formula.pequal comparison nilTerm
  let pequal := Formula.pequal a b
  let premise := consume common (relation false a b) notNil false proof
    (addHypbox common (theoremInstance notTOrNotNil [("X", comparison)]))
  let clause := axiomInstance equalWhenDiff [("X", a), ("Y", b)]
  consume common isNil pequal true premise (addHypbox common (commute pequal isNil clause))

def equalFromPequal (common : Option Formula) (a b : Term) (proof : Appeal) : Appeal :=
  let rule := axiomInstance equalWhenSame [("X", a), ("Y", b)]
  consume common (.pequal a b) (relation false a b) false proof (addHypbox common rule)

def iffFromEqualProof (common : Option Formula) (a b : Term) (proof : Appeal) : Appeal :=
  let rule := theoremInstance iffFromEqual [("X", a), ("Y", b)]
  consume common (relation false a b) (relation true a b) false proof (addHypbox common rule)

def reflexive (common : Option Formula) (term : Term) : Appeal :=
  addHypbox common (axiomInstance reflexivity [("X", term)])

def symmetric (common : Option Formula) (a b : Term) (proof : Appeal) : Appeal :=
  let rule := theoremInstance pequalSymmetry [("X", a), ("Y", b)]
  consume common (.pequal a b) (.pequal b a) false proof (addHypbox common rule)

def transitive (common : Option Formula) (a b c : Term) (ab bc : Appeal) : Appeal :=
  let rule := theoremInstance pequalTransitivity [("X", a), ("Y", b), ("Z", c)]
  let ac := Formula.pequal a c
  let bcClaim := Formula.pequal b c
  let partialProof := consume common (.pequal a b) (∼bcClaim ⋎ ac) false ab
    (addHypbox common rule)
  consume common bcClaim ac false bc partialProof

def condition (pairs : List Equality) (goal : Formula) : Formula :=
  pairs.foldr (fun pair rest => ∼(.pequal pair.lhs pair.rhs) ⋎ rest) goal

def consumeArguments (common : Option Formula) (goal : Formula)
    (implication : Appeal) : List Equality → Appeal
  | [] => implication
  | pair :: rest =>
    let next := consume common (.pequal pair.lhs pair.rhs) (condition rest goal)
      false pair.proof implication
    consumeArguments common goal next rest

def namedPequal (common : Option Formula) (name : String) (pairs : List Equality) : Appeal :=
  let goal := Formula.pequal (.call name (Equality.leftArgs pairs)) (.call name (Equality.rightArgs pairs))
  let scheme := node .functionalEquality (condition pairs goal)
  consumeArguments common goal (addHypbox common scheme) pairs

def betaJoin (common : Option Formula) (formals : List String) (body : Term)
    (pairs : List Equality) (bodyProof : Appeal) : Appeal :=
  let a := Term.lambda formals body (Equality.leftArgs pairs)
  let b := Term.lambda formals body (Equality.rightArgs pairs)
  let bindings := formals.zip pairs
  let aBody := body.substitute (Bindings.substitution Equality.lhs bindings)
  let bBody := body.substitute (Bindings.substitution Equality.rhs bindings)
  let aBeta := addHypbox common (node .betaReduction (.pequal a aBody))
  let bBeta := addHypbox common (node .betaReduction (.pequal b bBody))
  transitive common a bBody b (transitive common a aBody bBody aBeta bodyProof)
    (symmetric common b bBody bBeta)

mutual
  /-- Dual substitution descends into caller-scoped actuals. At a nested
  lambda the equal actuals provide a fresh binding list for its closed body. -/
  def dualTerm (common : Option Formula) (bindings : Bindings) : Term → Appeal
    | .var name =>
      match bindings.lookup name with
      | some pair => pair.proof
      | none => reflexive common (.var name)
    | .quote value => reflexive common (.quote value)
    | .call name args => namedPequal common name (dualArguments common bindings args)
    | .lambda formals body actuals =>
      let pairs := dualArguments common bindings actuals
      betaJoin common formals body pairs (dualTerm common (formals.zip pairs) body)

  def dualArguments (common : Option Formula) (bindings : Bindings) : Arguments → List Equality
    | .nil => []
    | .cons head tail =>
      let lhs := head.substitute (Bindings.substitution Equality.lhs bindings)
      let rhs := head.substitute (Bindings.substitution Equality.rhs bindings)
      ⟨lhs, rhs, dualTerm common bindings head⟩ :: dualArguments common bindings tail
end

def Step.argumentProofs (step : Step) (proofs : List Appeal) : List Equality :=
  let common := step.target.box.formula
  step.children.zipWith (fun child proof =>
    ⟨child.lhs, child.rhs, pequalFromEqual common child.lhs child.rhs proof⟩) proofs

/-- Construct the Level 1 appeal from the ordered child appeals. The guard
and input contract justify this particular output. -/
def Step.witness (step : Step) (proofs : List Appeal) : Option Appeal := do
  let head ← step.kind.head? step.target.lhs
  let common := step.target.box.formula
  let pairs := step.argumentProofs proofs
  let pequal := match head with
    | .named name => namedPequal common name pairs
    | .lambda formals body =>
      betaJoin common formals body pairs (dualTerm common (formals.zip pairs) body)
  let equal := equalFromPequal common step.target.lhs step.target.rhs pequal
  return if step.target.iffp then iffFromEqualProof common step.target.lhs step.target.rhs equal else equal

/-- Check the local fields, recipe facts and ordered incoming proofs, then
construct the lower-level appeal. -/
def Step.reduce (step : Step) (ctx : Context) (proofs : List Appeal) : Option Appeal :=
  if step.reductionGuard ctx && step.childrenGuard ctx proofs then step.witness proofs else none

end Silmaril.Milawa.Level8.Congruence
