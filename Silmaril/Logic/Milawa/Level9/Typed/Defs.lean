module

public import Silmaril.Logic.Milawa.Level9.Defs
public import Silmaril.Logic.Milawa.ClauseRewrite.Ordered.Defs

@[expose] public section

namespace Silmaril.Milawa.Level9.Typed

open OrderedRewrite (Batch)
open ClauseRewrite
open Level1 (Appeal)

/-- The pinned unconditional lambda branch keeps the post-beta recursive
FAIL even in ONCE mode. The directional traces are in source order. -/
def slowTrace (world : World) (term : Term) : Option Level8.Trace := do
  let rhs ← variableBeta (world.urwn != 0 && world.betamode != "NIL") term
  let box : Level8.Hypbox := ⟨[], []⟩
  let fail := Level8.Trace.leaf ⟨box, term, term, true⟩ .fail
  if world.urwn = 0 then return fail
  match term with
  | .lambda _ _ (.cons arg .nil) =>
    let child := Level8.Trace.leaf ⟨box, arg, arg, false⟩ .fail
    let same := Level8.Trace.congruence ⟨box, term, term, true⟩ .lambdaEquivByArgs [child]
    if world.betamode = "NIL" then return same
    let header : Level8.TraceHeader := ⟨box, term, rhs, true⟩
    let beta := Level8.Trace.leaf header .beta
    let recursive := Level8.Trace.leaf ⟨box, rhs, rhs, true⟩ .fail
    return .transitivity header (.transitivity header same beta) recursive
  | _ => return fail

/-- Build the proof schedule from the ordered IFF traces. Each weakening
introduces the current todo/done hypbox during proof construction. -/
def forwardSteps : List Level8.Trace → List Term → List Level8.CcStep → List Level8.CcStep
  | [], _, steps => steps
  | trace :: todo, done, steps =>
    let box : Level8.Hypbox := ⟨todo.map (·.header.lhs), done⟩
    let header := trace.header
    let contextual := Level8.Trace.weakening { header with box } trace
    let step : Level8.CcStep := ⟨header.lhs, box, .rewrite contextual⟩
    forwardSteps todo (header.rhs :: done) (step :: steps)

/-- Permute the forward result into the reverse done clause using only
propositional appeals. The positions of repeated literals are retained. -/
def reverseResidual (proof : Appeal) : List Term → List Term → Appeal
  | [], _ => proof
  | term :: todo, done =>
    reverseResidual (advance term ⟨todo, done⟩ proof) todo (term :: done)

structure Prepared where
  traces : List Level8.Trace
  steps : Batch
  residual : Appeal

def prepare (ctx : Context) (worlds : List World) (input : RuleAppeal) : Option Prepared := do
  let residual ← input.sourceResidual ctx worlds
  let world ← World.resolve ctx input.worldIndex worlds
  let traces ← input.original.mapM (slowTrace world)
  let steps ← Batch.ofList (forwardSteps traces [] [])
  return ⟨traces, steps, residual⟩

def Prepared.children (plan : Prepared) (input : RuleAppeal) : List Appeal :=
  [reverseResidual plan.residual input.result []]

def Prepared.guard (plan : Prepared) (ctx : Context) (input : RuleAppeal) : Bool :=
  (plan.traces.map (·.header.lhs) == input.original) &&
    (plan.traces.map (·.header.rhs) == input.result) &&
    (plan.steps.premises.residual == clause input.result.reverse) &&
    plan.steps.premises.forced.isEmpty && (plan.steps.goal == input.conclusion) &&
    plan.steps.guard ctx (plan.children input)

def linkedGuard (ctx : Context) (worlds : List World) (input : RuleAppeal) : Bool :=
  match prepare ctx worlds input with
  | none => false
  | some plan => plan.guard ctx input

def build (ctx : Context) (worlds : List World) (input : RuleAppeal) : Option Appeal := do
  let plan ← prepare ctx worlds input
  if plan.guard ctx input then plan.steps.build ctx (plan.children input) else none

end Silmaril.Milawa.Level9.Typed
