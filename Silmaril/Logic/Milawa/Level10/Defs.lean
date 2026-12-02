module

public import Silmaril.Logic.Milawa.World.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10

open ClauseRewrite
open Level1 (Appeal)

/-- Fast and slow plans carry the same first five source fields; the slow case
also carries the exact CCStep list. -/
structure PlanFields where
  original : List Term
  prime : List Term
  theoryName : String
  forced : List Formula

inductive Plan where
  | fast (fields : PlanFields)
  | slow (fields : PlanFields) (steps : List Step)

def Plan.fields : Plan → PlanFields
  | .fast fields | .slow fields _ => fields

structure RuleAppeal where
  method : String := "RW.CREWRITE-CLAUSE-PLAN-COMPILER"
  conclusion : Formula
  children : List Appeal
  worldIndex : Nat
  plan : Plan

/-- The source variable branch fails with an empty assumption database.
The lambda branch records the argument trace before beta and, unless it
stops at ONCE or a zero rlimit, the final variable trace. -/
def traceFor (betaMode : String) (rlimit : Nat) (lhs rhs : Term)
    (box : Hypbox) : Option Trace :=
  match lhs with
  | .var _ => some (.fail box lhs rhs true)
  | .lambda _ _ (.cons actual .nil) =>
    let arg := Trace.fail box actual actual false
    let congruence := Trace.lambdaEquivByArgs box lhs lhs true arg
    if betaMode = "NIL" then some congruence else
      let beta := Trace.betaReduction box lhs rhs true
      let first := Trace.transitivity box lhs rhs true congruence beta
      if rlimit = 0 || betaMode = "ONCE" then some first else
        some (.transitivity box lhs rhs true first (.fail box rhs rhs true))
  | _ => none

def takeStep (betaMode : String) (rlimit : Nat) (lhs : Term) (box : Hypbox) : Option Step := do
  let rhs ← variableBeta (betaMode != "NIL") lhs
  let trace ← traceFor betaMode rlimit lhs rhs box
  return ⟨⟨lhs, rhs, box⟩, trace⟩

def assumptionsDisabled (world : World) : Bool :=
  !(world.assmPrimaryp || world.assmSecondaryp || world.assmDirectp || world.assmNegativep)

def rewrite (world : World) (_theoryName : String) (original : List Term) :
    Option (List Term × List Step) :=
  if assumptionsDisabled world then
    scan (takeStep world.betamode world.rlimit) original [] []
  else none

/-- A plan's residual, when present, precedes its already-deduplicated forced goals. -/
def orderedPremises (prime : List Term) (forced : List Formula) : List Formula :=
  (clause prime).toList ++ forced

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
    let recordMatches := match input.plan with
      | .fast _ => true
      | .slow _ stored => stored == steps
    if fields.original.all (termAtbl ctx) && fields.prime == prime && fields.forced.isEmpty &&
        recordMatches && input.conclusion == goal &&
        input.children.map Appeal.claim == orderedPremises fields.prime fields.forced then
      some steps
    else none

def RuleAppeal.sourceGuard (input : RuleAppeal) (ctx : Context) (worlds : List World) : Bool :=
  (input.sourceSteps ctx worlds).isSome

def RuleAppeal.candidate (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option Appeal := do
  let steps ← input.sourceSteps ctx worlds
  let child ← input.children.head?
  rewindSteps child (steps.map Step.toTransition)

def RuleAppeal.lower (input : RuleAppeal) (ctx : Context)
    (worlds : List World) : Option Appeal := do
  let proof ← input.candidate ctx worlds
  checkWitness ctx input.conclusion input.children proof

def ruleLevel (worlds : List World) : Level RuleAppeal where
  check ctx input := (input.lower ctx worlds).map Appeal.claim

end Silmaril.Milawa.Level10
