module

public import Silmaril.Languages.Python.Core.Closure.Try.Defs

public section
namespace Silmaril.Proofs.Languages.Python.Core.Closure.Try

open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Try

variable {layout : Layout} {first second operand read : Type}
  {left : Operations layout first operand read} {right : Operations layout second operand read}
  {project : first → second}

private theorem step_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (active : Option RuntimeError) (env : first) (action : Action layout operand) :
    mapReached project (step left active env action) = step right active (project env) action := by
  cases action with
  | store slot input =>
    simp only [step, ← eval]
    cases left.eval env input with
    | error error reached => rfl
    | ok value reached =>
      change mapReached project (match left.write reached slot value with
        | .ok after => .ok () after
        | .error failure => .error failure reached) = (match right.write (project reached) slot value with
        | .ok after => .ok () after
        | .error failure => .error failure (project reached))
      rw [← write]
      cases left.write reached slot value <;> rfl
  | storeAttribute receiver name source =>
    simp only [step, ← eval]
    cases left.eval env source with
    | error error reached => rfl
    | ok value reached =>
      change mapReached project (match left.eval reached receiver with
        | .ok target after => .error (target.rejectStockAttributeStore (left.heap after) name) after
        | .error failure after => .error failure after) = _
      have read := eval reached receiver
      change _ = (match right.eval (project reached) receiver with
        | .ok target after => EStateM.Result.error (target.rejectStockAttributeStore (right.heap after) name) after
        | .error failure after => (EStateM.Result.error failure after : EStateM.Result Failure second Unit))
      rw [← read]
      cases left.eval reached receiver with
      | error => rfl
      | ok target after => simp [mapReached, heaps]
  | assert input message =>
    simp only [step, ← eval]
    cases left.eval env input with
    | error error reached => rfl
    | ok value reached =>
      change mapReached project (if value.truth (left.heap reached) then .ok () reached
        else assertionFailure left.eval reached message) =
        if value.truth (right.heap (project reached)) then .ok () (project reached)
        else assertionFailure right.eval (project reached) message
      rw [← heaps]
      split
      · rfl
      · cases message with
        | none => rfl
        | some payload =>
          simp only [assertionFailure, ← eval]
          cases left.eval reached payload with
          | error => rfl
          | ok value _ => cases value <;> rfl
  | reraise => rfl

private theorem suite_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (active : Option RuntimeError) (env : first) (actions : List (Action layout operand)) :
    (runSuite left active env actions).map project = runSuite right active (project env) actions := by
  induction actions generalizing env with
  | nil => rfl
  | cons action rest ih =>
    simp only [runSuite, ← step_project eval heaps write]
    cases step left active env action with
    | error error reached => rfl
    | ok result reached => exact ih reached

theorem run_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (reads : ∀ env, left.readName env = right.readName (project env))
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (env : first) (plan : Plan layout operand read) :
    (run left env plan).map project = run right (project env) plan := by
  unfold run
  rw [← suite_project eval heaps write]
  generalize runSuite left none env plan.body = protectedSuite
  obtain ⟨reached, result⟩ := protectedSuite
  cases result with
  | ok result =>
    cases result
    exact suite_project eval heaps write none reached plan.otherwise
  | error failure =>
    cases failure with
    | defined pending =>
      simp only [Outcome.map, ← reads]
      cases selectHandler (left.readName reached) pending.classify plan.handlers with
      | error error => rfl
      | ok selected =>
        cases selected with
        | none => rfl
        | some body => exact suite_project eval heaps write (some pending) reached body
    | _ => rfl

end Silmaril.Proofs.Languages.Python.Core.Closure.Try
