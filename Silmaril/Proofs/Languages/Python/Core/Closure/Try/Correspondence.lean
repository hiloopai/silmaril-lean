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
    (eval : ∀ env input, left.eval env input = right.eval (project env) input)
    (truth : ∀ env value, left.truth env value = right.truth (project env) value)
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (active : Option RuntimeError) (env : first) (action : Action layout operand) :
    (step left active env action).map project = step right active (project env) action := by
  cases action with
  | store slot input =>
    simp only [step, ← eval]
    cases left.eval env input with
    | error error => rfl
    | ok value => exact write env slot value
  | assert input =>
    simp only [step, ← eval, ← truth]
    cases left.eval env input with
    | error error => rfl
    | ok value =>
      change (if left.truth env value then Except.ok env else .error (Failure.defined .assertionError)).map project =
        (if left.truth env value then .ok (project env) else .error (Failure.defined .assertionError))
      split <;> rfl
  | reraise => rfl

private theorem suite_project
    (eval : ∀ env input, left.eval env input = right.eval (project env) input)
    (truth : ∀ env value, left.truth env value = right.truth (project env) value)
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (active : Option RuntimeError) (env : first) (actions : List (Action layout operand)) :
    (runSuite left active env actions).map project = runSuite right active (project env) actions := by
  induction actions generalizing env with
  | nil => rfl
  | cons action rest ih =>
    simp only [runSuite, ← step_project eval truth write]
    cases step left active env action with
    | error error => rfl
    | ok reached => exact ih reached

theorem run_project
    (eval : ∀ env input, left.eval env input = right.eval (project env) input)
    (reads : ∀ env, left.readName env = right.readName (project env))
    (truth : ∀ env value, left.truth env value = right.truth (project env) value)
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (env : first) (plan : Plan layout operand read) :
    (run left env plan).map project = run right (project env) plan := by
  unfold run
  rw [← suite_project eval truth write]
  generalize runSuite left none env plan.body = protectedSuite
  obtain ⟨reached, result⟩ := protectedSuite
  cases result with
  | ok result =>
    cases result
    exact suite_project eval truth write none reached plan.otherwise
  | error failure =>
    cases failure with
    | defined pending =>
      simp only [Outcome.map, ← reads]
      cases selectHandler (left.readName reached) pending.classify plan.handlers with
      | error error => rfl
      | ok selected =>
        cases selected with
        | none => rfl
        | some body => exact suite_project eval truth write (some pending) reached body
    | _ => rfl

end Silmaril.Proofs.Languages.Python.Core.Closure.Try
