module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Transport.Defs
import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Thms
import Silmaril.Languages.Python.Core.Closure.TupleEquality.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.TuplePairTransport

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ExceptionalTry (Arm SelectedArm selectHandler)
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Transport
open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Executor (CodeTable Body Event evalTupleContentsIn)
open Silmaril.Languages.Python.Core.Module.Functions (Session reachedSession)
open Silmaril.Languages.Python.Core.Module.TupleDispatch (Element)

theorem project_compared_unequal (session : Session) (selected : Selected) (events : List Event) (heap : Heap)
    (actual : Core.Module.TupleDispatch.Object) (expected : List Element) (left right : List Int)
    (flat : selected.site.nestedExpected = none)
    (readExpected : expectation session.globals heap selected.site.expected = .ok (.tuple expected))
    (compared : TupleEquality.compare heap (.tupleObject actual) (.tuple expected) = .ok (.unequal left right)) :
    project session (settle selected session.globals events (.finished heap (.ok (.tupleObject actual)))) =
      (reachedSession session.globals heap session.lists session.classBuilder,
        some (.raised (.raisedInstance (.assertionTuplePair actual expected)))) := by
  rw [settle_compared _ _ _ _ _ _ _ (by simpa [Site.readExpected, flat] using readExpected)
    (by simpa [Site.compare, flat] using compared)]
  rfl

theorem project_tracked_unequal (session : Session) (table : CodeTable) (selected : Selected)
    (definition : Dispatch.Definition Body selected.closure.code.layout)
    (environment : Call.Environment selected.closure.code.layout)
    (items : List (TupleItem selected.closure.code.layout)) (first : Int) (tail : List Int) (extraFuel : Nat)
    (resolved : Dispatch.resolve table selected.closure.code = .ok definition)
    (bound : Dispatch.bindDefinition selected.closure definition (selected.site.actuals.map Value.int)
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
        some (.raised (.raisedInstance (.assertionTuplePair actual (selected.site.expected.map Element.int))))) := by
  have run := trackedReturn session table selected definition environment items ((first :: tail).map Element.int)
    extraFuel resolved bound body returned
  dsimp only at run ⊢
  rw [run]
  have compared := TupleEquality.compare_fresh environment.1 first tail selected.site.expected
    actualBound expectedNonempty expectedBound
  dsimp only at compared
  simp only [ite_eq_right unequal] at compared
  exact project_compared_unequal session selected _ _ _ _ _ _ flat readExpected compared

theorem finish_matched {scope : Source.Scope} (session reached : Session) (observed : Observation)
    (actual : Core.Module.TupleDispatch.Object) (expected : List Element)
    (handlers : List (Arm (TryStep scope))) (otherwise cleanup : List (TryStep scope))
    (arm : SelectedArm (TryStep scope)) (name : String)
    (delivered : project session observed = (reached, some (.raised (.raisedInstance (.assertionTuplePair actual expected)))))
    (selected : selectHandler matchHandler reached
      (.raised (.raisedInstance (.assertionTuplePair actual expected))) handlers = .ok (some arm))
    (target : arm.target = some name) :
    finishTry? session observed (.body handlers otherwise cleanup) =
      some (.suite (reached.bindGlobal name (.exceptionInstance (.assertionTuplePair actual expected)))
        arm.body (.arm cleanup (some name) (some (.raised (.raisedInstance (.assertionTuplePair actual expected)))))) := by
  rw [finishTry?, delivered]
  simp [finishTrySuite, Completion.isPythonError, selected, target, bindCaught, Completion.handlerInstance?, RuntimeError.handlerInstance?]

theorem finish_unmatched {scope : Source.Scope} (session reached : Session) (observed : Observation)
    (actual : Core.Module.TupleDispatch.Object) (expected : List Element)
    (handlers : List (Arm (TryStep scope))) (otherwise cleanup : List (TryStep scope))
    (delivered : project session observed = (reached, some (.raised (.raisedInstance (.assertionTuplePair actual expected)))))
    (notSelected : selectHandler matchHandler reached
      (.raised (.raisedInstance (.assertionTuplePair actual expected))) handlers = .ok none) :
    finishTry? session observed (.body handlers otherwise cleanup) =
      some (tryCleanup reached (.raised (.raisedInstance (.assertionTuplePair actual expected))) cleanup) := by
  rw [finishTry?, delivered]
  simp [finishTrySuite, Completion.isPythonError, notSelected]

theorem seeded_raised_pair (space : Core.Module.SeededCall.Namespace) (site : Site) (heap : Heap) (events : List Event)
    (descriptor : Helper) (actual : Core.Module.TupleDispatch.Object) (expected : List Element) (left right : List Int) :
    let helper : HelperObservation := ⟨descriptor, .tupleObject actual, .tuple expected, .unequal left right⟩
    let observation : Observation := ⟨helper.result, heap, events, some (.ok (.tupleObject actual)), some helper⟩
    let settled := (settleSeeded space site observation).1
    settled.binding = .error (.raised (.runtime (.raisedInstance (.assertionTuplePair actual expected)))) ∧
      settled.calls = [⟨site.inner, ⟨.ok (.tupleObject actual), none⟩⟩,
        ⟨site.outer, ⟨.error (.raised (.assertionError (.tuplePair (left.map Element.int) (right.map Element.int)))), none⟩⟩] :=
  ⟨rfl, rfl⟩

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.TuplePairTransport
