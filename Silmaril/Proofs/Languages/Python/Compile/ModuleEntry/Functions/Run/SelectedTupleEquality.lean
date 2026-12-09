module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Defs
import Silmaril.Languages.Python.Core.Closure.Executor.Thms
import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Thms
import Silmaril.Languages.Python.Core.Closure.TupleEquality.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality
open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Executor
open Silmaril.Languages.Python.Core.Module.Functions (Session TopFunction)
open Silmaril.Languages.Python.Core.Module.TupleDispatch (Element)
open Silmaril.Languages.Python.Core.Module.SeededCall (Namespace)

private theorem literalActuals {layout : Layout} (globals : GlobalLookup) (frame : Frame layout) (heap : Heap)
    (actuals : List Int) :
    prepareArguments (Operand.evalWith .ordinary globals frame) (actuals.map fun n => .literal (.int n)) heap =
      .ok (actuals.map Value.int) heap := by
  induction actuals with
  | nil => rfl
  | cons n rest ih =>
    simp [List.map_cons, prepareArguments, Operand.evalWith, pure, EStateM.pure, ih]

theorem entered (session : Session) (table : CodeTable) (selected : Selected)
    (definition : Dispatch.Definition Body selected.closure.code.layout)
    (environment : Call.Environment selected.closure.code.layout)
    (resolved : Dispatch.resolve table selected.closure.code = .ok definition)
    (bound : Dispatch.bindDefinition selected.closure definition (selected.site.actuals.map Value.int)
      session.heap = .ok environment) :
    let slot : Slot ⟨1, 0, 0⟩ := .local 0
    let saved : Call.Saved Continuation := ⟨_, callerFrame, some (.store slot, .ret (.read slot))⟩
    advanceWith table session.globals session.classBuilder (.running session.heap callerFrame (callerBody selected) []) =
      some (some (.enter (.function selected.closure)),
        .running environment.1 environment.2 definition.body [saved]) := by
  dsimp only
  have evaluated : evalCallIn session.globals session.heap callerFrame (.literal (.function selected.closure))
      (selected.site.actuals.map fun n => .literal (.int n)) =
        .ok (.function selected.closure, selected.site.actuals.map Value.int) session.heap := by
    simp [evalCallIn, evalCallWith, prepareCall, Operand.evalWith, pure, EStateM.pure, literalActuals]
  simp [callerBody, advanceWith, invoke, evaluated, Value.nativeCallable?, Dispatch.dispatch, resolved, bound, enter]

theorem trackedReturn (session : Session) (table : CodeTable) (selected : Selected)
    (definition : Dispatch.Definition Body selected.closure.code.layout)
    (environment : Call.Environment selected.closure.code.layout)
    (items : List (TupleItem selected.closure.code.layout)) (contents : List Element) (extraFuel : Nat)
    (resolved : Dispatch.resolve table selected.closure.code = .ok definition)
    (bound : Dispatch.bindDefinition selected.closure definition (selected.site.actuals.map Value.int)
      session.heap = .ok environment)
    (body : definition.body = .ret (.trackedTuple items false))
    (evaluated : evalTupleContentsIn session.globals environment.1 environment.2 items = .ok contents) :
    let (actual, reached) := environment.1.materializeFreshTuple contents
    runSelected session table (extraFuel + 6) selected = settle selected session.globals
      [.enter (.function selected.closure), .resume (.ok actual), .complete (.ok actual)] (.finished reached (.ok actual)) := by
  have entry := entered session table selected definition environment resolved bound
  dsimp only at entry ⊢
  have packed := evalTrackedTuple_fresh environment.1 session.globals environment.2 items evaluated
  unfold runSelected
  rw [runPrefixWith, entry]
  simp [runPrefixWith, body, advanceWith, Operand.prepareIn, Operand.evalWith, packed, Call.finish, receive,
    resumeStore, Frame.write, Frame.read, readHeap, withHeap]
  cases extraFuel <;> simp [runPrefixWith, advanceWith]

theorem seededResult_of_compareNested (heap : Heap) (descriptor : Helper)
    (object : Core.Module.TupleDispatch.Object) (expected : List Element)
    (comparison : TupleEquality.Comparison)
    (compared : TupleEquality.compareNested heap (.tupleObject object) (.tuple expected) = .ok comparison) :
    (⟨descriptor, .tupleObject object, .tuple expected, comparison⟩ : HelperObservation).seededResult =
      Core.Module.SeededCall.invoke (.helper .assertEqual) [.tupleObject object, .returnedTuple expected] := by
  by_cases checked : TupleEquality.nestedReturnProfile heap object && TupleEquality.nestedLiteralProfile expected
  · by_cases equal : Core.Module.TupleDispatch.equalContents object.contents expected
    <;> simp [TupleEquality.compareNested, checked, equal, pure, Except.pure] at compared
    <;> simp [← compared, HelperObservation.seededResult, Core.Module.SeededCall.invoke,
      Core.Module.SeededCall.Request.decode, equal]
  · simp [TupleEquality.compareNested, checked, bind, Except.bind, throw] at compared

theorem settle_returnValue (selected : Selected) (globals : GlobalLookup) (events : List Event) (heap : Heap)
    (actual : Value) :
    let observed := settle selected globals events (.finished heap (.ok actual))
    observed.heap = heap ∧ observed.inner = some (.ok actual) := by
  dsimp only
  cases prepared : selected.site.readExpected globals heap with
  | error error => simp [settle, prepared]
  | ok expected => cases compared : selected.site.compare heap actual expected <;> simp [settle, prepared, compared]

theorem trackedFresh (session : Session) (table : CodeTable) (selected : Selected)
    (definition : Dispatch.Definition Body selected.closure.code.layout)
    (environment : Call.Environment selected.closure.code.layout)
    (items : List (TupleItem selected.closure.code.layout)) (head : Element) (tail : List Element) (extraFuel : Nat)
    (resolved : Dispatch.resolve table selected.closure.code = .ok definition)
    (bound : Dispatch.bindDefinition selected.closure definition (selected.site.actuals.map Value.int)
      session.heap = .ok environment)
    (body : definition.body = .ret (.trackedTuple items false))
    (evaluated : evalTupleContentsIn session.globals environment.1 environment.2 items = .ok (head :: tail)) :
    let observed := runSelected session table (extraFuel + 6) selected
    let object : Silmaril.Languages.Python.Core.Module.TupleDispatch.Object := ⟨some environment.1.next, head :: tail⟩
    observed.inner = some (.ok (.tupleObject object)) ∧
      observed.heap = (environment.1.allocate (.tuple (head :: tail))).2 ∧
      observed.heap.tupleWitness? object = some .allocated := by
  have run := trackedReturn session table selected definition environment items (head :: tail) extraFuel resolved bound body evaluated
  dsimp only at run ⊢
  rw [run]
  have actual := settle_returnValue selected session.globals
    [.enter (.function selected.closure), .resume (.ok (environment.1.materializeFreshTuple (head :: tail)).1),
      .complete (.ok (environment.1.materializeFreshTuple (head :: tail)).1)]
    (environment.1.materializeFreshTuple (head :: tail)).2 (environment.1.materializeFreshTuple (head :: tail)).1
  refine ⟨actual.2, actual.1, ?_⟩
  rw [actual.1]
  exact TupleEquality.fresh_witness environment.1 head tail

theorem selectedFinite_project (session : Session) (rows : Finite.Executor.CodeRows)
    (heap : Finite.HeapTable) (fuel : Nat) (selected : Selected) :
    (runSelectedFinite session rows heap fuel selected).1 = runSelected { session with heap := heap.project }
      rows.project fuel selected :=
  congrArg (fun (events, state) => settle selected session.globals events state)
    (Finite.Executor.runPrefixWith_project rows session.globals session.classBuilder fuel
      (.running ⟨heap, callerFrame⟩ (callerBody selected) []))

theorem publishedFinite_project (session : Session) (rows : Finite.Executor.CodeRows)
    (heap : Finite.HeapTable) (fuel : Nat) (name : String) (fn : TopFunction) (site : Site) :
    (runPublishedFinite session rows heap fuel name fn site).1 =
      runPublished { session with heap := heap.project } rows.project fuel name fn site := by
  let base := { session with heap := heap.project }
  change (runPublishedFinite base rows heap fuel name fn site).1 = runPublished base rows.project fuel name fn site
  have heapBase : { base with heap := heap.project } = base := rfl
  simp only [runPublishedFinite, runPublished, heapBase]
  cases resolved : Dispatch.resolve rows.project fn.ref with
  | error failure => simp [Session.publish, resolved, Except.map, base]
  | ok definition =>
    let reached := base.bindGlobal name fn.value
    have published : base.publish rows.project name fn = .ok reached := by simp [Session.publish, resolved, Except.map, reached]
    rw [published]
    cases selection : select (ordinaryLookup reached) rows.project [fn.closure] site with
    | error failure => simp [selection]
    | ok selected =>
      have keeps : { reached with heap := heap.project } = reached := rfl
      simpa [selection, keeps] using selectedFinite_project reached rows heap fuel selected

theorem expectation_value (globals : GlobalLookup) (heap : Finite.HeapTable) (expected : List Int) :
    expectation globals heap.project expected = .ok (.tuple (expected.map Element.int)) := by
  have view := (TupleEquality.literal_operand globals
    (⟨Fin.elim0, Fin.elim0, Fin.elim0⟩ : Frame ⟨0, 0, 0⟩) heap expected).2
  unfold expectation
  simp only [Operand.prepareIn, Operand.evalWith, readHeap, Preparation.ordinary] at view
  generalize readback : evalArgumentTupleIn globals heap.project
    (⟨Fin.elim0, Fin.elim0, Fin.elim0⟩ : Frame ⟨0, 0, 0⟩) (expected.map fun n => .literal (.int n)) = computed at view ⊢
  cases computed <;> simp_all [withHeap]

theorem seededResult_of_compare (heap : Heap) (descriptor : Helper) (object :
    Silmaril.Languages.Python.Core.Module.TupleDispatch.Object) (expected : List Element)
    (comparison : TupleEquality.Comparison)
    (compared : TupleEquality.compare heap (.tupleObject object) (.tuple expected) = .ok comparison) :
    (⟨descriptor, .tupleObject object, .tuple expected, comparison⟩ : HelperObservation).seededResult =
      Silmaril.Languages.Python.Core.Module.SeededCall.invoke (.helper .assertEqual) [.tupleObject object, .returnedTuple expected] := by
  unfold TupleEquality.compare at compared
  cases h : TupleEquality.prepare heap (.tupleObject object) (.tuple expected) with
  | error failure => simp [h, bind, Except.bind] at compared
  | ok pair =>
    rcases pair with ⟨left, right⟩
    have helper := TupleEquality.seeded_compare heap object expected left right h
    obtain ⟨_, l, r⟩ := (TupleEquality.prepare_iff heap object expected left right).mp h
    have leftEq := ((TupleEquality.integers_iff _ _).mp l).1
    have rightEq := ((TupleEquality.integers_iff _ _).mp r).1
    rw [helper]
    by_cases same : left = right
    · simp [h, bind, Except.bind, pure, Except.pure, same] at compared
      subst comparison
      simp [HelperObservation.seededResult, same]
    · simp [h, bind, Except.bind, pure, Except.pure, same] at compared
      subst comparison
      simp [HelperObservation.seededResult, same, leftEq, rightEq]

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality
