module

public import Silmaril.Logic.Milawa.Level8.Inference.Defs

@[expose] public section

namespace Silmaril.Milawa.Level8

open Inference
open Level1 (Appeal)
local infixr:65 " ⋎ " => Formula.por
local prefix:75 "∼" => Formula.pnot

/-- The four negative encodings whose source negative term guts are NIL. -/
inductive NonquotedObvious where
  | notNil | ifNil | equalNil | iffNil
  deriving DecidableEq, Repr

def NonquotedObvious.term : NonquotedObvious → Term
  | .notNil => notTerm nilTerm
  | .ifNil => ifTerm nilTerm nilTerm truthTerm
  | .equalNil => binary "EQUAL" nilTerm nilTerm
  | .iffNil => binary "IFF" nilTerm nilTerm

/-- Additional facts for the selected nonquoted witness. The term's own
arity is supplied by its header check. NOT also uses its defining IF. -/
def NonquotedObvious.Facts (form : NonquotedObvious) (ctx : Context) : Prop :=
  notTOrNotNil ∈ ctx.theorems ∧
    match form with
    | .notNil =>
      ctx.hasArity "IF" 3 = true ∧ definitionOfNot ∈ ctx.axioms ∧
        transitivityOfPequal ∈ ctx.theorems
    | .ifNil | .equalNil => True
    | .iffNil => reflexivityOfIff ∈ ctx.theorems

/-- Memberships for the selected quoted literal proof. -/
def QuotedFacts (ctx : Context) (value : Object) : Prop :=
  if value = .truth then literal truthTerm ∈ ctx.axioms
  else equalWhenSame ∈ ctx.axioms ∧ notTOrNotNil ∈ ctx.theorems

/-- Select nonquoted facts through the existing recognizer. The quoted
branch retains its original clause-membership interface. -/
def ObviousFacts (ctx : Context) (term : Term) : Prop :=
  if negativeNil term then
    ∃ form : NonquotedObvious, term = form.term ∧ form.Facts ctx
  else
    ∃ value, term = .quote value ∧ QuotedFacts ctx value

def notNilFromT (common : Option Formula) (term : Term) (proof : Appeal) : Appeal :=
  let rule := theoremInstance notTOrNotNil [("X", term)]
  consume common (.pequal term truthTerm) (literal term) false proof (addHypbox common rule)

/-- The local Level 1 reduction of CLAUSE.OBVIOUS-TERM-BLDR.
Closed IF and EQUAL computations use the Level 1 base-evaluation rule. -/
def obviousWitness (term : Term) : Appeal :=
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

end Silmaril.Milawa.Level8
