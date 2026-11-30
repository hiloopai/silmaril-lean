module

public import Silmaril.Languages.Python.Core.Closure.Try.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Try.Correspondence

public section
namespace Silmaril.Languages.Python.Core.Closure.Try

variable {layout : Layout} {first second operand read : Type}
  {left : Operations layout first operand read} {right : Operations layout second operand read}
  {project : first → second}

theorem run_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (reads : ∀ env, left.readName env = right.readName (project env))
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (env : first) (plan : Plan layout operand read) :
    (run left env plan).map project = run right (project env) plan :=
  Proofs.Languages.Python.Core.Closure.Try.run_project eval reads heaps write env plan

theorem storeAttribute_rhs_failure
    (ops : Operations layout first operand read) (active : Option RuntimeError)
    (before reached : first) (receiver source : operand) (name : String) (failure : Failure)
    (rhs : ops.eval before source = .error failure reached) :
    step ops active before (.storeAttribute receiver name source) = .error failure reached := by
  simp [step, rhs]

theorem assert_message_skipped
    (ops : Operations layout first operand read) (active : Option RuntimeError)
    (before reached : first) (test : operand) (message : Option operand) (value : Value)
    (evaluated : ops.eval before test = .ok value reached) (truth : value.truth (ops.heap reached) = true) :
    step ops active before (.assert test message) = .ok () reached := by
  simp [step, evaluated, truth]

theorem assert_message_raised
    (ops : Operations layout first operand read) (active : Option RuntimeError) (before reached after : first)
    (test message : operand) (value : Value) (text : Core.Text)
    (evaluated : ops.eval before test = .ok value reached) (truth : value.truth (ops.heap reached) = false)
    (payload : ops.eval reached message = .ok (.text text) after) :
    step ops active before (.assert test (some message)) =
      .error (.defined (.raisedInstance (.message .assertionError text))) after := by
  simp [step, evaluated, truth, assertionFailure, payload]

theorem run_selected
    (ops : Operations layout first operand read) (before reached : first)
    (plan : Plan layout operand read) (pending : RuntimeError) (actions : List (Action layout operand))
    (failed : runSuite ops none before plan.body = ⟨reached, .error (.defined pending)⟩)
    (selected : selectHandler (ops.readName reached) pending.classify plan.handlers = .ok (some actions)) :
    run ops before plan = runSuite ops (some pending) reached actions := by
  simp only [run, failed, selected]

theorem run_filter_failure
    (ops : Operations layout first operand read) (before reached : first)
    (plan : Plan layout operand read) (pending : RuntimeError) (failure : Failure)
    (failed : runSuite ops none before plan.body = ⟨reached, .error (.defined pending)⟩)
    (filterError : selectHandler (ops.readName reached) pending.classify plan.handlers = .error failure) :
    run ops before plan = ⟨reached, .error failure⟩ := by
  simp only [run, failed, filterError]

theorem run_profile_failure
    (ops : Operations layout first operand read) (before reached : first)
    (plan : Plan layout operand read) (failure : Failure)
    (failed : runSuite ops none before plan.body = ⟨reached, .error failure⟩)
    (outside : ∀ error, failure ≠ .defined error) :
    run ops before plan = ⟨reached, .error failure⟩ := by
  cases failure <;> simp_all [run]

theorem selected_reraise
    (ops : Operations layout first operand read) (before reached : first)
    (plan : Plan layout operand read) (pending : RuntimeError)
    (failed : runSuite ops none before plan.body = ⟨reached, .error (.defined pending)⟩)
    (selected : selectHandler (ops.readName reached) pending.classify plan.handlers = .ok (some [.reraise])) :
    run ops before plan = ⟨reached, .error (.defined pending)⟩ := by
  exact run_selected ops before reached plan pending [.reraise] failed selected

theorem filter_lookup_precedes_validation (load : read → Except Failure Value)
    (actual : ExceptionClass) (names : List read) {failure : Failure}
    (missing : names.mapM load = .error failure) :
    matchFilter load actual (.tuple names) = .error failure := by
  rw [matchFilter, missing]
  rfl

theorem filter_validation_precedes_matching (load : read → Except Failure Value)
    (actual : ExceptionClass) (names : List read) {values : List Value} {failure : Failure}
    (built : names.mapM load = .ok values) (invalid : values.mapM checkedClass = .error failure) :
    matchFilter load actual (.tuple names) = .error failure := by
  rw [matchFilter, built]
  change (values.mapM checkedClass).map _ = _
  rw [invalid]
  rfl

end Silmaril.Languages.Python.Core.Closure.Try
