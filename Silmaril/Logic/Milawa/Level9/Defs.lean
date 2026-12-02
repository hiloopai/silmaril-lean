module

public import Silmaril.Logic.Milawa.World.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Defs

@[expose] public section

namespace Silmaril.Milawa.Level9

open ClauseRewrite
open Level1 (Appeal)

/-- Source RW.WORLD-UREWRITE-LIST-BLDR exposes the four extras as typed fields. -/
structure RuleAppeal where
  method : String := "RW.WORLD-UREWRITE-LIST-BLDR"
  conclusion : Formula
  children : List Appeal
  original : List Term
  result : List Term
  theoryName : String
  worldIndex : Nat

/-- The scope's slow trace projected to its RHS agrees with the fast result.
For a nonzero budget, an enabled lambda step continues on the actual variable,
which is unchanged even if the remaining budget is zero. -/
def rewrite (world : World) (_theoryName : String) (original : List Term) : Option (List Term) :=
  original.mapM (variableBeta (world.urwn != 0 && world.betamode != "NIL"))

/-- A single exact residual is the local source rule's ordered child vector.
The enclosing world checks are included at this entry point. -/
def RuleAppeal.sourceResidual (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option Appeal := do
  if input.method != "RW.WORLD-UREWRITE-LIST-BLDR" then
    none
  else
    let world ← World.resolve ctx input.worldIndex worlds
    let goal ← clause input.original
    let residual ← clause input.result
    let [child] := input.children | none
    if input.original.all (termAtbl ctx) && input.conclusion == goal &&
        child.claim == residual && rewrite world input.theoryName input.original == some input.result then
      some child
    else none

def RuleAppeal.sourceGuard (input : RuleAppeal) (ctx : Context) (worlds : List World) : Bool :=
  (input.sourceResidual ctx worlds).isSome

/-- First rebracket the forward residual into the done order; then substitute
the source literals while walking from the last position to the first. -/
def compile (proof : Appeal) : List Term → List Term → List Term → List Transition → Option Appeal
  | [], [], _, steps => rewindSteps proof steps
  | lhs :: original, rhs :: todo, done, steps =>
    let box : Hypbox := ⟨todo, done⟩
    -- The pending source suffix determines the boxes used by the backward pass.
    let step : Transition := ⟨lhs, rhs, ⟨original, done⟩⟩
    compile (advance rhs box proof) original todo (rhs :: done) (step :: steps)
  | _, _, _, _ => none

def RuleAppeal.candidate (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option Appeal := do
  let proof ← input.sourceResidual ctx worlds
  compile proof input.original input.result [] []

def RuleAppeal.lower (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option Appeal := do
  let proof ← input.candidate ctx worlds
  checkWitness ctx input.conclusion input.children proof

def ruleLevel (worlds : List World) : Level RuleAppeal where
  check ctx input := (input.lower ctx worlds).map Appeal.claim

end Silmaril.Milawa.Level9
