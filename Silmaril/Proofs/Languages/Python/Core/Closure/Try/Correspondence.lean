module

public import Silmaril.Languages.Python.Core.Closure.Try.Defs

public section
namespace Silmaril.Proofs.Languages.Python.Core.Closure.Try

open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Try

variable {layout : Layout} {first second operand read : Type}
  {left : Operations layout first operand read} {right : Operations layout second operand read}
  {project : first → second}

private theorem assertionFailure_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (heaps : ∀ env, left.heap env = right.heap (project env)) (env : first) (message : Option operand) :
    mapReached project (assertionFailure left.eval left.heap env message) =
      assertionFailure right.eval right.heap (project env) message := by
  cases message with
  | none => rfl
  | some payload =>
    simp only [assertionFailure, ← eval]
    cases left.eval env payload with
    | error => rfl
    | ok value after =>
      cases value <;> try rfl
      case assertionTuple actual =>
        dsimp only [mapReached]
        rw [heaps after]
        by_cases h : (right.heap (project after)).hasAssertionTuple actual = true <;> simp [h]
      case flatList list =>
        dsimp only [mapReached]
        rw [heaps after]
        by_cases h : ((right.heap (project after)).flatListContents? list).isSome = true <;> simp [h]

theorem step_project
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
  | discard input =>
    simp only [step, ← eval]
    cases left.eval env input <;> rfl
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
        else assertionFailure left.eval left.heap reached message) =
        if value.truth (right.heap (project reached)) then .ok () (project reached)
        else assertionFailure right.eval right.heap (project reached) message
      rw [← heaps]
      split
      · rfl
      · exact assertionFailure_project eval heaps reached message
  | assertIntegerMessage tests message =>
    simp only [step]
    induction tests generalizing env with
    | nil => rfl
    | cons input rest ih =>
      simp only [integerMessageStep, ← eval]
      cases left.eval env input with
      | error => rfl
      | ok value reached =>
        simp only [mapReached]
        rw [← heaps]
        by_cases truth : value.truth (left.heap reached) = true
        · simp only [truth, ite_true]
          exact ih reached
        · simp only [truth, ← eval]
          cases left.eval reached message with
          | error => rfl
          | ok value _ => cases value <;> rfl
  | assertConjunction tests message =>
    simp only [step]
    induction tests generalizing env with
    | nil => rfl
    | cons input rest ih =>
      simp only [conjunctionStep, ← eval]
      cases left.eval env input with
      | error => rfl
      | ok value reached =>
        simp only [mapReached, ← heaps]
        by_cases truth : value.truth (left.heap reached) = true
        · simp only [truth, ite_true]
          exact ih reached
        · simp only [truth]
          exact assertionFailure_project eval heaps reached (some message)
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

private theorem settle_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (reads : ∀ env, left.readName env = right.readName (project env))
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (protectedSuite : Outcome first) (plan : Plan layout operand read) :
    (settle left plan protectedSuite).map project = settle right plan (protectedSuite.map project) := by
  unfold settle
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

theorem run_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (reads : ∀ env, left.readName env = right.readName (project env))
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (env : first) (plan : Plan layout operand read) :
    (run left env plan).map project = run right (project env) plan := by
  unfold run
  rw [settle_project eval reads heaps write, suite_project eval heaps write]

theorem afterCall_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (reads : ∀ env, left.readName env = right.readName (project env))
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (env : first) (plan : Plan layout operand read) (result : Except RuntimeError Value) :
    (afterCall left env plan result).map project = afterCall right (project env) plan result := by
  cases result with
  | ok => exact run_project eval reads heaps write env plan
  | error pending => exact settle_project eval reads heaps write ⟨env, .error (.defined pending)⟩ plan

theorem afterStore_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (reads : ∀ env, left.readName env = right.readName (project env))
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (slot : Slot layout) (plan : Plan layout operand read) (result : EStateM.Result Failure first Value) :
    (afterStore left slot plan result).map project = afterStore right slot plan (mapReached project result) := by
  cases result with
  | error failure reached => exact settle_project eval reads heaps write ⟨reached, .error failure⟩ plan
  | ok value reached =>
    simp only [afterStore, mapReached, ← write]
    cases left.write reached slot value with
    | ok bound => exact run_project eval reads heaps write bound plan
    | error failure => exact settle_project eval reads heaps write ⟨reached, .error failure⟩ plan

end Silmaril.Proofs.Languages.Python.Core.Closure.Try
