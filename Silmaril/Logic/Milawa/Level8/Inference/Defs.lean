module

public import Silmaril.Logic.Milawa.Level8.Defs

public section

namespace Silmaril.Milawa.Level8.Inference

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

end Silmaril.Milawa.Level8.Inference
