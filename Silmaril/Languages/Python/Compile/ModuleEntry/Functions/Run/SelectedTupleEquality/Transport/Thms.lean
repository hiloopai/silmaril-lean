module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Transport.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.TuplePairTransport
import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Thms

public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Transport

open Core.Closure (Heap Value TupleItem RuntimeError ExceptionInstance ExceptionClass)
open Core.Closure.Executor (Body CodeTable Event Fault evalTupleContentsIn)
open Core.Module.Functions (Session reachedSession)
open Core.Module.TupleDispatch (Element)
open Core.Module.SeededCall (Namespace)

/-- A reached unequal comparison puts the actual returned identity and
literal expectation in the single tuple-pair argument. -/
theorem project_compared_unequal (session : Session) (selected : Selected) (events : List Event) (heap : Heap)
    (actual : Core.Module.TupleDispatch.Object) (expected : List Element) (left right : List Int)
    (flat : selected.site.nestedExpected = none)
    (readExpected : expectation session.globals heap selected.site.expected = .ok (.tuple expected))
    (compared : Core.Closure.TupleEquality.compare heap (.tupleObject actual) (.tuple expected) = .ok (.unequal left right)) :
    project session (settle selected session.globals events (.finished heap (.ok (.tupleObject actual)))) =
      (reachedSession session.globals heap session.lists session.classBuilder,
        some (.raised (.raisedInstance (.assertionTuplePair actual expected)))) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.TuplePairTransport.project_compared_unequal
    session selected events heap actual expected left right flat readExpected compared

/-- Reach the actual exception from the checked binder and executor path,
not from an assumed initial exception or a fabricated return descriptor. -/
theorem project_tracked_unequal (session : Session) (table : CodeTable) (selected : Selected)
    (definition : Core.Closure.Dispatch.Definition Body selected.closure.code.layout)
    (environment : Core.Closure.Call.Environment selected.closure.code.layout)
    (items : List (TupleItem selected.closure.code.layout)) (first : Int) (tail : List Int) (extraFuel : Nat)
    (resolved : Core.Closure.Dispatch.resolve table selected.closure.code = .ok definition)
    (bound : Core.Closure.Dispatch.bindDefinition selected.closure definition (selected.site.actuals.map Value.int)
      session.heap = .ok environment)
    (body : definition.body = .ret (.trackedTuple items false))
    (returned : evalTupleContentsIn session.globals environment.1 environment.2 items =
      .ok ((first :: tail).map Element.int))
    (actualBound : (first :: tail).length ≤ 3) (expectedNonempty : 0 < selected.site.expected.length)
    (expectedBound : selected.site.expected.length ≤ 3) (unequal : first :: tail ≠ selected.site.expected)
    (flat : selected.site.nestedExpected = none)
    (readExpected : expectation session.globals (environment.1.allocate (.tuple ((first :: tail).map Element.int))).2
      selected.site.expected = .ok (.tuple (selected.site.expected.map Element.int))) :
    let actual : Core.Module.TupleDispatch.Object := ⟨some environment.1.next, (first :: tail).map Element.int⟩
    let heap := (environment.1.allocate (.tuple ((first :: tail).map Element.int))).2
    project session (runSelected session table (extraFuel + 6) selected) =
      (reachedSession session.globals heap session.lists session.classBuilder,
        some (.raised (.raisedInstance (.assertionTuplePair actual (selected.site.expected.map Element.int))))) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.TuplePairTransport.project_tracked_unequal
    session table selected definition environment items first tail extraFuel resolved bound body returned
    actualBound expectedNonempty expectedBound unequal flat readExpected

/-- Finite delivery is exactly the Ordinary delivery after projection. -/
theorem finishTry_finite_project {scope : Source.Scope} (session published : Session)
    (rows : Core.Closure.Finite.Executor.CodeRows) (heap : Core.Closure.Finite.HeapTable)
    (fuel : Nat) (name : String) (fn : Core.Module.Functions.TopFunction) (site : Site) (phase : TryPhase scope) :
    finishTry? published (runPublishedFinite session rows heap fuel name fn site).1 phase =
      finishTry? published (runPublished { session with heap := heap.project } rows.project fuel name fn site) phase := by
  rw [publishedFinite_project]

/-- Named handlers classify the instance as an assertion, without asking
for a textual rendering or a new tuple. -/
theorem match_tuplePair (session : Session) (name : String) (kind : ExceptionClass)
    (actual : Core.Module.TupleDispatch.Object) (expected : List Element)
    (found : session.globals name = some (.exceptionClass kind)) :
    matchHandler session (.raised (.raisedInstance (.assertionTuplePair actual expected))) name =
      .ok (decide (kind.catches .assertionError)) := by
  simp [matchHandler, Core.Closure.Exception.matchClass, found, Core.Closure.Exception.handlerClass,
    Core.Closure.Exception.HandlerClass.checked, RuntimeError.classify, ExceptionInstance.classify, Except.map, Except.mapError]

/-- Binding the selected target keeps the same instance payload also saved
as the active exception in the arm. -/
theorem finish_matched {scope : Source.Scope} (session reached : Session) (observed : Observation)
    (actual : Core.Module.TupleDispatch.Object) (expected : List Element)
    (handlers : List (ExceptionalTry.Arm (TryStep scope))) (otherwise cleanup : List (TryStep scope))
    (arm : ExceptionalTry.SelectedArm (TryStep scope)) (name : String)
    (delivered : project session observed = (reached, some (.raised (.raisedInstance (.assertionTuplePair actual expected)))))
    (selected : ExceptionalTry.selectHandler matchHandler reached
      (.raised (.raisedInstance (.assertionTuplePair actual expected))) handlers = .ok (some arm))
    (target : arm.target = some name) :
    finishTry? session observed (.body handlers otherwise cleanup) =
      some (.suite (reached.bindGlobal name (.exceptionInstance (.assertionTuplePair actual expected)))
        arm.body (.arm cleanup (some name) (some (.raised (.raisedInstance (.assertionTuplePair actual expected)))))) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.TuplePairTransport.finish_matched
    session reached observed actual expected handlers otherwise cleanup arm name delivered selected target

/-- No matching arm preserves the pending instance through cleanup. -/
theorem finish_unmatched {scope : Source.Scope} (session reached : Session) (observed : Observation)
    (actual : Core.Module.TupleDispatch.Object) (expected : List Element)
    (handlers : List (ExceptionalTry.Arm (TryStep scope))) (otherwise cleanup : List (TryStep scope))
    (delivered : project session observed = (reached, some (.raised (.raisedInstance (.assertionTuplePair actual expected)))))
    (notSelected : ExceptionalTry.selectHandler matchHandler reached
      (.raised (.raisedInstance (.assertionTuplePair actual expected))) handlers = .ok none) :
    finishTry? session observed (.body handlers otherwise cleanup) =
      some (tryCleanup reached (.raised (.raisedInstance (.assertionTuplePair actual expected))) cleanup) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.TuplePairTransport.finish_unmatched
    session reached observed actual expected handlers otherwise cleanup delivered notSelected

theorem reraise_pair {scope : Source.Scope} (table : CodeTable) (session : Session) (name : String)
    (actual : Core.Module.TupleDispatch.Object) (expected : List Element) :
    let pending : Completion := .raised (.raisedInstance (.assertionTuplePair actual expected))
    advanceTry (scope := scope) table (.suite session [.reraise] (.arm [] (some name) (some pending))) =
      ([], .done (session.unbindGlobal name) pending) := rfl

theorem cleanup_pair {scope : Source.Scope} (table : CodeTable) (session : Session)
    (actual : Core.Module.TupleDispatch.Object) (expected : List Element) :
    let pending : Completion := .raised (.raisedInstance (.assertionTuplePair actual expected))
    advanceTry (scope := scope) table (.suite session [] (.cleanup pending)) = ([], .done session pending) := rfl

theorem fault_skips_handlers {scope : Source.Scope} (session : Session) (heap : Heap) (events : List Event)
    (fault : Fault) (handlers : List (ExceptionalTry.Arm (TryStep scope))) (otherwise cleanup : List (TryStep scope)) :
    finishTry? session ⟨.error (.executorFault fault), heap, events, none, none⟩ (.body handlers otherwise cleanup) =
      some (.done (reachedSession session.globals heap session.lists session.classBuilder) (.executorFault fault)) := rfl

theorem cutoff_not_delivered {scope : Source.Scope} (session : Session) (heap : Heap) (events : List Event)
    (phase : TryPhase scope) :
    project session ⟨.error .cutoff, heap, events, none, none⟩ =
      (reachedSession session.globals heap session.lists session.classBuilder, none) ∧
    finishTry? session ⟨.error .cutoff, heap, events, none, none⟩ phase = none := ⟨rfl, rfl⟩

/-- Seeded keeps the exact instance for handlers and the actual two
observations for the inner return and legacy helper. -/
theorem seeded_raised_pair (space : Namespace) (site : Site) (heap : Heap) (events : List Event)
    (descriptor : Helper) (actual : Core.Module.TupleDispatch.Object) (expected : List Element) (left right : List Int) :
    let helper : HelperObservation := ⟨descriptor, .tupleObject actual, .tuple expected, .unequal left right⟩
    let observed : Observation := ⟨helper.result, heap, events, some (.ok (.tupleObject actual)), some helper⟩
    let settled := (settleSeeded space site observed).1
    settled.binding = .error (.raised (.runtime (.raisedInstance (.assertionTuplePair actual expected)))) ∧
      settled.calls = [⟨site.inner, ⟨.ok (.tupleObject actual), none⟩⟩,
        ⟨site.outer, ⟨.error (.raised (.assertionError (.tuplePair (left.map Element.int) (right.map Element.int)))), none⟩⟩] :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.TuplePairTransport.seeded_raised_pair
    space site heap events descriptor actual expected left right

theorem seeded_bind_pair (space : Namespace) (name : String)
    (actual : Core.Module.TupleDispatch.Object) (expected : List Element) :
    Seeded.bindCaught space name (.raised (.runtime (.raisedInstance (.assertionTuplePair actual expected)))) =
      .ok (space.bindGlobal name (.exceptionInstance (.assertionTuplePair actual expected))) := rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Transport
