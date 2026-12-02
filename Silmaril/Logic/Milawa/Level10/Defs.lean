module

public import Silmaril.Logic.Milawa.Level10.Special.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10

open ClauseRewrite
open Level1 (Appeal)

/-- Recompute the restricted live world result. These traces have no forces and
no step closes the clause. A fast plan checks the summary. A slow plan also
compares the full stored CCStep list. -/
def RuleAppeal.sourceSteps (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option (List Step) := do
  if input.method != "RW.CREWRITE-CLAUSE-PLAN-COMPILER" then
    none
  else
    let world ← World.resolve ctx input.worldIndex worlds
    let fields := input.plan.fields
    let goal ← clause fields.original
    let (prime, steps) ← rewrite world fields.theoryName fields.original
    if fields.original.all (termAtbl ctx) && fields.prime == prime && fields.forced.isEmpty &&
        input.plan.recordMatches steps && input.conclusion == goal &&
        input.children.map Appeal.claim == orderedPremises fields.prime fields.forced then
      some steps
    else none

def RuleAppeal.sourceOpenGuard (input : RuleAppeal) (ctx : Context) (worlds : List World) : Bool :=
  (input.sourceSteps ctx worlds).isSome

def RuleAppeal.openCandidate (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option Appeal := do
  let steps ← input.sourceSteps ctx worlds
  let child ← input.children.head?
  rewindSteps child (steps.map Step.toTransition)

def RuleAppeal.sourceGuard (input : RuleAppeal) (ctx : Context) (worlds : List World) : Bool :=
  input.sourceOpenGuard ctx worlds || (input.sourceSpecial ctx worlds).isSome

def RuleAppeal.candidate (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option Appeal :=
  (input.openCandidate ctx worlds).orElse (fun _ => input.specialCandidate ctx worlds)

def RuleAppeal.lower (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option Appeal := do
  let proof ← input.candidate ctx worlds
  checkWitness ctx input.conclusion input.children proof

def ruleLevel (worlds : List World) : Level RuleAppeal where
  check ctx input := (input.lower ctx worlds).map Appeal.claim

end Silmaril.Milawa.Level10
