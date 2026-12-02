module

public import Silmaril.Logic.Milawa.Level11.Rewrite.Live.Thms
public import Silmaril.Logic.Milawa.Level10.Live.Thms
public import Silmaril.Logic.Milawa.Level10.Mixed.Defs
public import Silmaril.Logic.Milawa.Level11.Rewrite.Ground.Defs

/-! The restricted CREWRITE tactic handoff to the concrete live Level 10 rewriter. -/

@[expose] public section

namespace Silmaril.Milawa.Level11.Rewrite.Conditional

open Level1 (Appeal)
open ClauseRewrite.Live (StepRecord)

inductive Plan where
  | failed (original : Clause)
  | live (plan : Level10.Live.Plan)
  deriving DecidableEq, Repr

def Plan.view : Plan → PlanView
  | .failed original => .failed original
  | .live plan =>
    let fields := plan.fields
    .progressed fields.original (if fields.prime.isEmpty then none else some fields.prime)
      fields.forced

/-- Source shape for a failed row, and recomputation of a progressing row
against the selected checked world. The claim vector comes from the plan. -/
def Plan.sourceOk (ctx : Context) (worlds : List World) (index : Nat) : Plan → Bool
  | .failed original => !original.isEmpty && original.all Term.syntaxOk
  | .live plan =>
    (clauseFormula plan.fields.original).any fun goal =>
      Level10.Live.claimsGuard ctx worlds index plan goal
        (Level10.orderedPremises plan.fields.prime plan.fields.forced)

/-- Builder obligations for the batch selected by the live source guard. -/
def Plan.buildFacts (ctx : Context) (worlds : List World) (index : Nat) : Plan → Prop
  | .failed _ => True
  | .live plan => ∀ steps, Level10.Live.compute ctx worlds index plan = some steps →
      Level10.Live.BuildFacts ctx steps

def sourceFirst (ctx : Context) (worlds : List World) (index : Nat) (plan : Plan)
    (old current : Goals) : Bool :=
  plan.sourceOk ctx worlds index && crewriteFirstProjectionOk .general plan.view old current

def sourceAll (ctx : Context) (worlds : List World) (index : Nat) (plans : List Plan)
    (old current : Goals) : Bool :=
  (World.resolve ctx index worlds).isSome &&
    plans.all (Plan.sourceOk ctx worlds index) &&
    crewriteAllProjectionOk .general (plans.map Plan.view) old current

/-- A FAIL row passes its residual through. Each live row checks the scope
of the ordinary evaluator in the selected world and its own theory. -/
def Plan.groundOk (worlds : List World) (index : Nat) : Plan → Bool
  | .failed _ => true
  | .live p => groundInScope worlds index p.fields.theoryName p.fields.original

/-- The mixed wrapper evaluates the plan in the selected world's ordered
definitions. The caller's arities and proof tables still apply. -/
def mixedFirstOk (ctx : Context) (worlds : List World) (index : Nat) (plan : Plan)
    (old current : Goals) : Bool :=
  plan.groundOk worlds index &&
    sourceFirst (Level9.Mixed.worldContext ctx worlds index) worlds index plan old current

def mixedAllOk (ctx : Context) (worlds : List World) (index : Nat) (plans : List Plan)
    (old current : Goals) : Bool :=
  plans.all (Plan.groundOk worlds index) &&
    sourceAll (Level9.Mixed.worldContext ctx worlds index) worlds index plans old current

/-- The checked cumulative tables provide the lower recipe and clausification
requirements independently of the local plan and goal guard. -/
def mixedBridgeOk (ctx : Context) (forces : List Formula) : Bool :=
  Level10.Wrapper.checkContext ctx && (forces.isEmpty || Bridge.formulaEnvOk ctx)

/-- The checked clause, formula and CCStep decoders supplied by the raw
appeal codec. These functions only decode input and never supply proofs. -/
structure Decoders where
  term : Object → Option Term
  formula : Object → Option Formula
  step : Object → Option StepRecord

def decodeList {α : Type} (decode : Object → Option α) : Object → Option (List α)
  | .symbol "NIL" => some []
  | .cons head tail => return (← decode head) :: (← decodeList decode tail)
  | _ => none

/-- Decode the fields that the lower typed plan checker actually inspects.
Unknown term, formula, theory key or slow-record encodings fail closed. -/
def decodePlan (decoders : Decoders) : Object → Option Plan
  | .cons (.symbol "FAIL") (.cons original (.symbol "NIL")) => do
    return .failed (← decodeList decoders.term original)
  | .cons (.symbol tag)
      (.cons original (.cons prime (.cons (.symbol theory) (.cons forces
        (.cons stored (.symbol "NIL")))))) => do
    let record ← match tag, stored with
      | "FAST", .symbol "NIL" => some none
      | "SLOW", .cons .. => some <$> decodeList decoders.step stored
      | _, _ => none
    let fields : Level10.PlanFields :=
      ⟨← decodeList decoders.term original, ← decodeList decoders.term prime, theory,
        ← decodeList decoders.formula forces⟩
    return .live ⟨fields, record⟩
  | _ => none

def decodeFirst (decoders : Decoders) (ctx : Context) (worlds : List World) (raw : Object) :
    Option (CrewriteRequest ctx worlds Plan) := do
  let request ← resolveCrewriteFirst ctx worlds raw
  let plan ← decodePlan decoders request.records.raw
  return ⟨request.worldIndex, request.live, plan⟩

def decodeAll (decoders : Decoders) (ctx : Context) (worlds : List World) (raw : Object) :
    Option (CrewriteRequest ctx worlds (List Plan)) := do
  let request ← resolveCrewriteAll ctx worlds raw
  let plans ← request.records.mapM (fun record => decodePlan decoders record.raw)
  return ⟨request.worldIndex, request.live, plans⟩

/-- Invoke the concrete compiler with the residual followed by the restored
forces, then check the rebuilt original goal in Level 1. -/
def Plan.build {ctx : Context} (worlds : List World) (index : Nat) :
    (plan : Plan) → PlanInput ctx plan.view → Option (GoalVector ctx [plan.view.original])
  | .failed _, row => some row.residual
  | .live plan, row => do
    let goal ← clauseFormula plan.fields.original
    let parent ← Level10.Live.build ctx worlds index plan goal row.children
    GoalVector.check ctx [plan.fields.original] [parent]

def buildRows {ctx : Context} (worlds : List World) (index : Nat) :
    (plans : List Plan) → PlanInputs ctx (plans.map Plan.view) →
      Option (GoalVector ctx (plans.map (PlanView.original ∘ Plan.view)))
  | [], .nil => some ⟨[], rfl, rfl⟩
  | plan :: plans, .cons row rest => do
    let head ← plan.build worlds index row
    let tail ← buildRows worlds index plans rest
    return head.append tail

def buildFirst {ctx : Context} (worlds : List World) (index : Nat) (plan : Plan) (tail : Goals)
    (input : GoalVector ctx (plan.view.prime.toList ++ (tail ++ forcedClauses plan.view.forced))) :
    Option (GoalVector ctx (plan.view.original :: tail)) := do
  let (row, untouched) ← prepareGeneralCrewriteFirst plan.view tail input
  let head ← plan.build worlds index row
  return rebuildFirst head untouched

def buildAll {ctx : Context} (worlds : List World) (index : Nat) (plans : List Plan)
    (input : GoalVector ctx (residuals (plans.map Plan.view) ++
      forcedClauses (forcedAll (plans.map Plan.view)))) :
    Option (GoalVector ctx (plans.map (PlanView.original ∘ Plan.view))) := do
  let inputs ← prepareGeneralCrewriteAll (plans.map Plan.view) input
  buildRows worlds index plans inputs.rows

end Silmaril.Milawa.Level11.Rewrite.Conditional
