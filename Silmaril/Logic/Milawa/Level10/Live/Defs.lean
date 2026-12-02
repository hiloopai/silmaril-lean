module

public import Silmaril.Logic.Milawa.Level10.Typed.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Record.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Live.Assumptions.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10.Live

open OrderedRewrite (Batch)
open Level1 (Appeal)
open ClauseRewrite.Live (Control StepRecord crewrite Assumptions)

/-- The fast summary and the slow record share all plan fields. The slow
slot uses the exact projection of the supported Level 8 CCSteps. -/
structure Plan where
  fields : PlanFields
  record : Option (List StepRecord) := none
  deriving DecidableEq, Repr

def Plan.recordMatches (plan : Plan) (steps : List Level8.CcStep) : Bool :=
  match plan.record with
  | none => true
  | some stored => steps.mapM StepRecord.ofStep == some stored

/-- Compute the evidence of RW.CREWRITE-TAKE-STEP in the exact todo/done box. -/
def takeEvidence (ctrl : Control) (term : Term) (box : Level8.Hypbox) :
    Option Level8.StepEvidence := do
  let assms ← Assumptions.fromBox ctrl.world box
  match assms.database.contradiction with
  | some trace => return .contradiction trace
  | none =>
    let rewritten ← crewrite ctrl assms ctrl.world.rlimit ctrl.world.blimit [] term true {}
    return .rewrite rewritten.value

/-- RW.CREWRITE-CLAUSE-AUX. The stored record is in reverse processing order. -/
def sweep (ctrl : Control) :
    List Term → List Term → List Level8.CcStep → Option (List Level8.CcStep)
  | [], _, acc => some acc
  | term :: todo, done, acc => do
    let box : Level8.Hypbox := ⟨todo, done⟩
    let evidence ← takeEvidence ctrl term box
    let acc := ⟨term, box, evidence⟩ :: acc
    match evidence with
    | .contradiction _ => return acc
    | .rewrite trace =>
      let rhs := trace.header.rhs
      if Level8.obvious rhs then return acc
      else sweep ctrl todo (rhs :: done) acc

/-- Recompute the selected live world and check the declared slow record. -/
def compute (ctx : Context) (worlds : List World) (index : Nat) (plan : Plan) : Option Batch := do
  let world ← World.resolve ctx index worlds
  if !plan.fields.original.all (Level8.termAtbl ctx) then none else
  let steps ← sweep (Control.fromWorld ctx world plan.fields.theoryName) plan.fields.original [] []
  if !plan.recordMatches steps then none else
  Batch.ofList steps

def claimsGuard (ctx : Context) (worlds : List World) (index : Nat) (plan : Plan)
    (goal : Formula) (claims : List Formula) : Bool :=
  match compute ctx worlds index plan with
  | none => false
  | some steps => (goal == steps.goal) && Typed.recordClaimsGuard ctx plan.fields steps claims

def BuildFacts (ctx : Context) (steps : Batch) : Prop :=
  match steps.first.evidence with
  | .rewrite _ => steps.rewriteFacts ctx
  | .contradiction trace => Level8.CcStepContradictionFacts ctx steps.first.box trace ∧
      ∀ step ∈ steps.rest, step.rewriteFacts ctx

def build (ctx : Context) (worlds : List World) (index : Nat) (plan : Plan)
    (goal : Formula) (children : List Appeal) : Option Appeal := do
  let steps ← compute ctx worlds index plan
  if goal == steps.goal then Typed.buildRecord ctx plan.fields steps children else none

end Silmaril.Milawa.Level10.Live
