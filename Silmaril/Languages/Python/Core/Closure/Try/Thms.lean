module

public import Silmaril.Languages.Python.Core.Closure.Try.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Try.Correspondence

public section
namespace Silmaril.Languages.Python.Core.Closure.Try

variable {layout : Layout} {first second operand read : Type}
  {left : Operations layout first operand read} {right : Operations layout second operand read}
  {project : first → second}

theorem step_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (active : Option RuntimeError) (env : first) (action : Action layout operand) :
    mapReached project (step left active env action) = step right active (project env) action :=
  Proofs.Languages.Python.Core.Closure.Try.step_project eval heaps write active env action

theorem run_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (reads : ∀ env, left.readName env = right.readName (project env))
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (env : first) (plan : Plan layout operand read) :
    (run left env plan).map project = run right (project env) plan :=
  Proofs.Languages.Python.Core.Closure.Try.run_project eval reads heaps write env plan

theorem afterCall_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (reads : ∀ env, left.readName env = right.readName (project env))
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (env : first) (plan : Plan layout operand read) (result : Except RuntimeError Value) :
    (afterCall left env plan result).map project = afterCall right (project env) plan result :=
  Proofs.Languages.Python.Core.Closure.Try.afterCall_project eval reads heaps write env plan result

theorem afterStore_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (reads : ∀ env, left.readName env = right.readName (project env))
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (slot : Slot layout) (plan : Plan layout operand read) (result : EStateM.Result Failure first Value) :
    (afterStore left slot plan result).map project = afterStore right slot plan (mapReached project result) :=
  Proofs.Languages.Python.Core.Closure.Try.afterStore_project eval reads heaps write slot plan result

theorem afterStore_success (ops : Operations layout first operand read) (slot : Slot layout)
    (plan : Plan layout operand read) (value : Value) (reached bound : first)
    (write : ops.write reached slot value = .ok bound) :
    afterStore ops slot plan (.ok value reached) = run ops bound plan := by
  simp [afterStore, write]

theorem afterStore_fault (ops : Operations layout first operand read) (slot : Slot layout)
    (plan : Plan layout operand read) (reached : first) (failure : Failure)
    (outside : ∀ error, failure ≠ .defined error) :
    afterStore ops slot plan (.error failure reached) = ⟨reached, .error failure⟩ := by
  cases failure <;> simp_all [afterStore, settle]

theorem afterStore_selected (ops : Operations layout first operand read) (slot : Slot layout)
    (plan : Plan layout operand read) (reached : first) (pending : RuntimeError) (actions : List (Action layout operand))
    (selected : selectHandler (ops.readName reached) pending.classify plan.handlers = .ok (some actions)) :
    afterStore ops slot plan (.error (.defined pending) reached) = runSuite ops (some pending) reached actions := by
  simp only [afterStore, settle, selected]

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

/-- A reached bytes argument is preserved as octets, not converted to text. -/
theorem assert_message_bytes
    (ops : Operations layout first operand read) (active : Option RuntimeError) (before reached after : first)
    (test message : operand) (value : Value) (contents : List UInt8)
    (evaluated : ops.eval before test = .ok value reached) (truth : value.truth (ops.heap reached) = false)
    (payload : ops.eval reached message = .ok (.bytes contents) after) :
    step ops active before (.assert test (some message)) =
      .error (.defined (.raisedInstance (.assertionBytes contents))) after := by
  simp [step, evaluated, truth, assertionFailure, payload]

/-- A condition error is not a false condition: the message is never read. -/
theorem assert_message_testError
    (ops : Operations layout first operand read) (active : Option RuntimeError)
    (before reached : first) (test : operand) (message : Option operand) (failure : Failure)
    (evaluated : ops.eval before test = .error failure reached) :
    step ops active before (.assert test message) = .error failure reached := by
  simp [step, evaluated]

/-- A reached message error supersedes the pending assertion, with its own state. -/
theorem assert_message_payloadError
    (ops : Operations layout first operand read) (active : Option RuntimeError)
    (before reached after : first) (test message : operand) (value : Value) (failure : Failure)
    (evaluated : ops.eval before test = .ok value reached) (truth : value.truth (ops.heap reached) = false)
    (payload : ops.eval reached message = .error failure after) :
    step ops active before (.assert test (some message)) = .error failure after := by
  simp [step, evaluated, truth, assertionFailure, payload]

/-- A reached flat list is the sole assertion argument, at its original
address. The witness is checked after message evaluation. -/
theorem assert_message_list
    (ops : Operations layout first operand read) (active : Option RuntimeError)
    (before reached after : first) (test message : operand) (value : Value) (list : FlatList)
    (evaluated : ops.eval before test = .ok value reached) (truth : value.truth (ops.heap reached) = false)
    (payload : ops.eval reached message = .ok (.flatList list) after)
    (live : ((ops.heap after).flatListContents? list).isSome = true) :
    step ops active before (.assert test (some message)) =
      .error (.defined (.raisedInstance (.assertionList ⟨list.address⟩))) after := by
  simp [step, evaluated, truth, assertionFailure, payload, live]

/-- The sole argument is the reached tuple object, not the condition's operands. -/
theorem assert_message_listTuple
    (ops : Operations layout first operand read) (active : Option RuntimeError)
    (before reached after : first) (test message : operand) (value : Value) (tuple : ListPairTuple)
    (evaluated : ops.eval before test = .ok value reached) (truth : value.truth (ops.heap reached) = false)
    (payload : ops.eval reached message = .ok (.listPairTuple tuple) after) :
    step ops active before (.assert test (some message)) =
      .error (.defined (.raisedInstance (.assertionListTuple tuple))) after := by
  simp [step, evaluated, truth, assertionFailure, payload]

theorem integerMessageStep_true
    (eval : first → operand → EStateM.Result Failure first Value) (heap : first → Heap)
    (message test : operand) (rest : List operand) (before reached : first) (value : Value)
    (evaluated : eval before test = .ok value reached) (truth : value.truth (heap reached) = true) :
    integerMessageStep eval heap message before (test :: rest) =
      integerMessageStep eval heap message reached rest := by
  simp [integerMessageStep, evaluated, truth]

theorem integerMessageStep_testError
    (eval : first → operand → EStateM.Result Failure first Value) (heap : first → Heap)
    (message test : operand) (rest : List operand) (before reached : first) (failure : Failure)
    (evaluated : eval before test = .error failure reached) :
    integerMessageStep eval heap message before (test :: rest) = .error failure reached := by
  simp [integerMessageStep, evaluated]

theorem integerMessageStep_payloadError
    (eval : first → operand → EStateM.Result Failure first Value) (heap : first → Heap)
    (message test : operand) (rest : List operand) (before reached after : first)
    (value : Value) (failure : Failure) (evaluated : eval before test = .ok value reached)
    (truth : value.truth (heap reached) = false) (payload : eval reached message = .error failure after) :
    integerMessageStep eval heap message before (test :: rest) = .error failure after := by
  simp [integerMessageStep, evaluated, truth, payload]

theorem integerMessageStep_payload
    (eval : first → operand → EStateM.Result Failure first Value) (heap : first → Heap)
    (message test : operand) (rest : List operand) (before reached after : first)
    (value : Value) (argument : Int) (evaluated : eval before test = .ok value reached)
    (truth : value.truth (heap reached) = false) (payload : eval reached message = .ok (.int argument) after) :
    integerMessageStep eval heap message before (test :: rest) =
      .error (.defined (.raisedInstance (.assertionScalar (.int argument)))) after := by
  simp [integerMessageStep, evaluated, truth, payload]

theorem conjunctionStep_true
    (eval : first → operand → EStateM.Result Failure first Value) (heap : first → Heap)
    (message test : operand) (rest : List operand) (before reached : first) (value : Value)
    (evaluated : eval before test = .ok value reached) (truth : value.truth (heap reached) = true) :
    conjunctionStep eval heap message before (test :: rest) =
      conjunctionStep eval heap message reached rest := by
  simp [conjunctionStep, evaluated, truth]

theorem conjunctionStep_testError
    (eval : first → operand → EStateM.Result Failure first Value) (heap : first → Heap)
    (message test : operand) (rest : List operand) (before reached : first) (failure : Failure)
    (evaluated : eval before test = .error failure reached) :
    conjunctionStep eval heap message before (test :: rest) = .error failure reached := by
  simp [conjunctionStep, evaluated]

theorem conjunctionStep_false
    (eval : first → operand → EStateM.Result Failure first Value) (heap : first → Heap)
    (message test : operand) (rest : List operand) (before reached : first) (value : Value)
    (evaluated : eval before test = .ok value reached) (truth : value.truth (heap reached) = false) :
    conjunctionStep eval heap message before (test :: rest) =
      assertionFailure eval heap reached (some message) := by
  simp [conjunctionStep, evaluated, truth]

theorem run_selected
    (ops : Operations layout first operand read) (before reached : first)
    (plan : Plan layout operand read) (pending : RuntimeError) (actions : List (Action layout operand))
    (failed : runSuite ops none before plan.body = ⟨reached, .error (.defined pending)⟩)
    (selected : selectHandler (ops.readName reached) pending.classify plan.handlers = .ok (some actions)) :
    run ops before plan = runSuite ops (some pending) reached actions := by
  simp only [run, settle, failed, selected]

theorem run_filter_failure
    (ops : Operations layout first operand read) (before reached : first)
    (plan : Plan layout operand read) (pending : RuntimeError) (failure : Failure)
    (failed : runSuite ops none before plan.body = ⟨reached, .error (.defined pending)⟩)
    (filterError : selectHandler (ops.readName reached) pending.classify plan.handlers = .error failure) :
    run ops before plan = ⟨reached, .error failure⟩ := by
  simp only [run, settle, failed, filterError]

theorem run_profile_failure
    (ops : Operations layout first operand read) (before reached : first)
    (plan : Plan layout operand read) (failure : Failure)
    (failed : runSuite ops none before plan.body = ⟨reached, .error failure⟩)
    (outside : ∀ error, failure ≠ .defined error) :
    run ops before plan = ⟨reached, .error failure⟩ := by
  cases failure <;> simp_all [run, settle]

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
