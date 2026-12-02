module

public import Silmaril.Logic.Milawa.Level10.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Ordered.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10.Typed

open OrderedRewrite (Batch)
open Level1 (Appeal)

/-- Check the source todo/done schedule in processing order. An open head
of the reverse record corresponds to exhausting todo. A closed head stops
at once and may leave unprocessed literals in its left hypbox. -/
def sweepOk : List Term → List Term → List Level8.CcStep → Bool
  | [], _, [] => true
  | lhs :: todo, done, step :: tail =>
    (step.term == lhs) && (step.box.left == todo) && (step.box.right == done) &&
    match step.residualGoal, step.evidence with
    | none, _ => tail.isEmpty
    | some _, .rewrite trace => sweepOk todo (trace.header.rhs :: done) tail
    | some _, .contradiction _ => false
  | _, _, _ => false

/-- The exact head projection of the ordered record. -/
def prime (head : Level8.CcStep) : List Term :=
  match head.residualGoal, head.evidence with
  | some _, .rewrite trace => trace.header.rhs :: head.box.right
  | _, _ => []

/-- Structural projections for an already constructed record. The producer
is responsible for the source rewriter's selection of its traces. -/
def recordShape (fields : PlanFields) (steps : Batch) : Bool :=
  sweepOk fields.original [] (steps.first :: steps.rest).reverse &&
    (fields.prime == prime steps.first) && (fields.forced == steps.premises.forced) &&
    (Level8.clause fields.original == some steps.goal) &&
    (Level8.clause fields.prime == steps.premises.residual)

def recordGuard (ctx : Context) (fields : PlanFields) (steps : Batch) (children : List Appeal) : Bool :=
  recordShape fields steps && steps.guard ctx children

def recordClaimsGuard (ctx : Context) (fields : PlanFields) (steps : Batch)
    (children : List Formula) : Bool :=
  recordShape fields steps && steps.claimGuard ctx children

def buildRecord (ctx : Context) (fields : PlanFields) (steps : Batch)
    (children : List Appeal) : Option Appeal :=
  if recordGuard ctx fields steps children then steps.build ctx children else none

/-- The source guards on #7040 already resolve the live world and check the
fast summary or exact stored slow record. Project its shared trace cases. -/
def recomputedBatch (ctx : Context) (worlds : List World) (input : RuleAppeal) : Option Batch := do
  let steps ← (input.sourceSteps ctx worlds).orElse fun _ => do
    let .truth box prior ← input.sourceSpecial ctx worlds | none
    return truthRecord box :: prior
  let projected ← steps.mapM ClauseRewrite.Step.toCcstep
  Batch.ofList projected

def linkedGuard (ctx : Context) (worlds : List World) (input : RuleAppeal) : Bool :=
  match recomputedBatch ctx worlds input with
  | none => false
  | some steps => (input.conclusion == steps.goal) &&
      recordGuard ctx input.plan.fields steps input.children

def build (ctx : Context) (worlds : List World) (input : RuleAppeal) : Option Appeal := do
  let steps ← recomputedBatch ctx worlds input
  if input.conclusion == steps.goal then
    buildRecord ctx input.plan.fields steps input.children
  else none

end Silmaril.Milawa.Level10.Typed
