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

/-- The disabled-assumption sweep for variables, unary identity beta redexes,
quoted T, and the selected outside IFF rule with variable relief. The record
terminates immediately at a quoted-T RHS. -/
def recomputeSteps (world : World) (theory : String) :
    List Term → List Term → List ClauseRewrite.Step → Option (List ClauseRewrite.Step)
  | [], _, record => some record
  | term :: todo, done, record => do
    let box : ClauseRewrite.Hypbox := ⟨todo, done⟩
    let step ← if term == trueTerm then some (truthRecord box) else
      match selectForcedRule world theory term with
      | some chosen =>
        let rhs := chosen.rule.rhs
        some ⟨⟨term, rhs, box⟩,
          .forcedVariableRule box term rhs chosen.rule chosen.sigma chosen.hypotheses⟩
      | none => takeStep world.betamode world.rlimit term box
    let record := step :: record
    if step.rhs == trueTerm then some record else
      recomputeSteps world theory todo (step.rhs :: done) record

/-- Resolve the live world and recompute the scoped source record. Fast
plans expose its summary through `recordShape`. Slow plans additionally
compare the exact stored record before projection to the shared compiler. -/
def recomputedBatch (ctx : Context) (worlds : List World) (input : RuleAppeal) : Option Batch := do
  if input.method != "RW.CREWRITE-CLAUSE-PLAN-COMPILER" then none else
  let world ← World.resolve ctx input.worldIndex worlds
  let fields := input.plan.fields
  if !assumptionsDisabled world || !fields.original.all (ClauseRewrite.termAtbl ctx) then none else
  let steps ← recomputeSteps world fields.theoryName fields.original [] []
  if !input.plan.recordMatches steps then none else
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
