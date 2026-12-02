module

public import Silmaril.Logic.Milawa.Level8.Defs

public section

namespace Silmaril.Milawa.Level8

namespace Inference

open Level1 (Appeal Method)

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

def node (method : Method) (claim : Formula) (children : List Appeal := []) : Appeal :=
  .node method claim children .none

def expand (a : Formula) (p : Appeal) : Appeal :=
  node .expansion (a ⋎ p.claim) [p]

def assoc (a b c : Formula) (p : Appeal) : Appeal :=
  node .associativity ((a ⋎ b) ⋎ c) [p]

def contract (a : Formula) (p : Appeal) : Appeal :=
  node .contraction a [p]

def cut (b c : Formula) (left right : Appeal) : Appeal :=
  node .cut (b ⋎ c) [left, right]

def commute (a b : Formula) (p : Appeal) : Appeal :=
  cut b a p (node .propositionalSchema (∼a ⋎ a))

def expandRight (b : Formula) (p : Appeal) : Appeal :=
  commute b p.claim (expand b p)

/-- The source's two modus ponens forms, with an optional common disjunct. -/
def consume (common : Option Formula) (a b : Formula) (negated : Bool)
    (fact implication : Appeal) : Appeal :=
  let premise := if negated then ∼a else a
  let condition := if negated then a else ∼a
  match common with
  | none =>
    let fact := expandRight b fact
    let (left, right) := if negated then (implication, fact) else (fact, implication)
    contract b (cut b b left right)
  | some p =>
    let fact := commute (b ⋎ p) premise (assoc b p premise (expand b fact))
    let implication := assoc p condition b implication
    let implication := commute (p ⋎ condition) b implication
    let implication := commute (b ⋎ p) condition (assoc b p condition implication)
    let (left, right) := if negated then (implication, fact) else (fact, implication)
    commute b p (contract (b ⋎ p) (cut (b ⋎ p) (b ⋎ p) left right))

def addHypbox (common : Option Formula) (proof : Appeal) : Appeal :=
  match common with
  | none => proof
  | some p => expand p proof

def instantiate (sigma : Substitution) (proof : Appeal) : Appeal :=
  .node .instantiation (proof.claim.substitute sigma) [proof] (.substitution sigma)

def theoremInstance (schema : Formula) (sigma : Substitution) : Appeal :=
  instantiate sigma (node .theorem schema)

def axiomInstance (schema : Formula) (sigma : Substitution) : Appeal :=
  instantiate sigma (node .axiom schema)

/-- Exact source THEOREM-NOT-T-OR-NOT-NIL clause. -/
def notTOrNotNil : Formula :=
  let x := Term.var "X"
  ∼(.pequal x truthTerm) ⋎ literal x

def notTFromNil (term : Term) (proof : Appeal) : Appeal :=
  let rule := theoremInstance notTOrNotNil [("X", term)]
  let negative := ∼(.pequal term truthTerm)
  consume none (.pequal term nilTerm) negative false proof
    (commute negative (literal term) rule)

end Inference

open Inference
open Level1 (Appeal)

local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def iffTruth : Term → Term → Formula := relation true

def iffFromPequal : Formula := ∼(.pequal x y) ⋎ iffTruth x y
def reflexivityOfIff : Formula := iffTruth x x
def transitivityOfPequal : Formula := ∼(.pequal x y) ⋎ ∼(.pequal y z) ⋎ .pequal x z
def equalWhenSame : Formula := ∼(.pequal x y) ⋎ relation false x y
def definitionOfNot : Formula :=
  .pequal (notTerm x) (ifTerm x nilTerm truthTerm)

def pequalReflexivity : Formula := .pequal x x

def pequalCommutativity : Formula := ∼(.pequal x y) ⋎ .pequal y x

def conversionFact (ctx : Context) (iffp : Bool) : Prop :=
  if iffp then iffFromPequal ∈ ctx.theorems else equalWhenSame ∈ ctx.axioms

def relationFromPequal (common : Option Formula) (iffp : Bool) (lhs rhs : Term)
    (proof : Appeal) : Appeal :=
  let sigma := [("X", lhs), ("Y", rhs)]
  let rule := if iffp then theoremInstance iffFromPequal sigma
              else axiomInstance equalWhenSame sigma
  consume common (.pequal lhs rhs) (relation iffp lhs rhs) false proof (addHypbox common rule)

def commutePequal (lhs rhs : Term) (proof : Appeal) : Appeal :=
  consume none (.pequal lhs rhs) (.pequal rhs lhs) false proof
    (theoremInstance pequalCommutativity [("X", lhs), ("Y", rhs)])

def transitivePequal (common : Option Formula) (a b c : Term) (first second : Appeal) : Appeal :=
  let ab := Formula.pequal a b
  let bc := Formula.pequal b c
  let ac := Formula.pequal a c
  let rule := theoremInstance transitivityOfPequal [("X", a), ("Y", b), ("Z", c)]
  let partialProof := consume common ab (∼bc ⋎ ac) false first (addHypbox common rule)
  consume common bc ac false second partialProof

/-- Source BUILD.NOT-PEQUAL-CONSTANTS for the second argument NIL. -/
def quoteNonNil (value : Object) : Appeal :=
  let term := Term.quote value
  let comparison := binary "EQUAL" term nilTerm
  let evaluation := node .baseEval (.pequal comparison nilTerm)
  let rule := axiomInstance equalWhenSame [("X", term), ("Y", nilTerm)]
  consume none (relation false term nilTerm) (literal term) true
    (notTFromNil comparison evaluation)
    (commute (literal term) (relation false term nilTerm) rule)

end Silmaril.Milawa.Level8
