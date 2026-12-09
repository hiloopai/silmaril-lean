module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

open Core.Closure (Heap Value Function TupleItem)
open Core.Closure.Executor (CodeTable Body GlobalLookup Fault Event evalTupleContentsIn)
open Core.Module.Functions (Session TopFunction)
open Core.Module.TupleDispatch (Element)
open Core.Module.SeededCall (Namespace)

/-- Lookup of the outer descriptor is before any inner action. -/
theorem select_outerError (lookup : String → Except Stop Value) (table : CodeTable) (published : List Function)
    (site : Site) (error : Stop) (missing : lookup site.outer = .error error) :
    select lookup table published site = .error error := by
  rw [select, missing]
  rfl

theorem select_otherHelper (lookup : String → Except Stop Value) (table : CodeTable) (published : List Function)
    (site : Site) (other : lookup site.outer = .ok .assertIsHelper) :
    select lookup table published site = .error .unsupported := by
  rw [select, other]
  rfl

/-- Retain the actual descriptors read from the same namespace and recorded
by this run, not one substituted by name or by its returned payload. -/
theorem select_checked (lookup : String → Except Stop Value) (table : CodeTable) (published : List Function)
    (site : Site) (closure : Function) (definition : Core.Closure.Dispatch.Definition Body closure.code.layout)
    (helper : lookup site.outer = .ok .assertEqualHelper) (inner : lookup site.inner = .ok (.function closure))
    (recorded : closure ∈ published ∧ closure.closureTuple.isNone = true)
    (resolved : Core.Closure.Dispatch.resolve table closure.code = .ok definition) (checked : returnProfile definition = true)
    (flat : site.nestedExpected = none) (positional : site.keywordActuals = none)
    (bounded : site.actuals.length ≤ 3 ∧ 0 < site.expected.length ∧ site.expected.length ≤ 3) :
    select lookup table published site = .ok ⟨site, .assertEqual, closure⟩ := by
  simp [select, helper, inner, recorded.1, recorded.2, resolved, flat, checked, bounded, positional, bind, Except.bind, pure,
    Except.pure]

theorem select_unrecorded (lookup : String → Except Stop Value) (table : CodeTable) (published : List Function)
    (site : Site) (closure : Function) (helper : lookup site.outer = .ok .assertEqualHelper)
    (inner : lookup site.inner = .ok (.function closure)) (outside : closure ∉ published) :
    select lookup table published site = .error .unsupported := by
  simp [select, helper, inner, outside, bind, Except.bind, throw]
  rfl

/-- In the standalone Ordinary operation, the evidence comes from the
actual preceding publication transition, whose session supplies lookup. -/
theorem runPublished_checked (session reached : Session) (table : CodeTable) (fuel : Nat) (name : String)
    (fn : TopFunction) (site : Site) (selected : Selected)
    (published : session.publish table name fn = .ok reached)
    (prepared : select (ordinaryLookup reached) table [fn.closure] site = .ok selected) :
    runPublished session table fuel name fn site = runSelected reached table fuel selected := by
  simp [runPublished, published, prepared]

/-- One actual executor entry, a real resume, and a returned descriptor from
the fresh tuple allocator in the reached heap. No second callee entry. -/
theorem trackedReturn (session : Session) (table : CodeTable) (selected : Selected)
    (definition : Core.Closure.Dispatch.Definition Body selected.closure.code.layout)
    (environment : Core.Closure.Call.Environment selected.closure.code.layout)
    (items : List (TupleItem selected.closure.code.layout)) (contents : List Element) (extraFuel : Nat)
    (resolved : Core.Closure.Dispatch.resolve table selected.closure.code = .ok definition)
    (bound : Core.Closure.Dispatch.bindDefinition selected.closure definition (selected.site.actuals.map Value.int)
      session.heap = .ok environment)
    (body : definition.body = .ret (.trackedTuple items false))
    (evaluated : evalTupleContentsIn session.globals environment.1 environment.2 items = .ok contents) :
    let (actual, reached) := environment.1.materializeFreshTuple contents
    runSelected session table (extraFuel + 6) selected = settle selected session.globals
      [.enter (.function selected.closure), .resume (.ok actual), .complete (.ok actual)] (.finished reached (.ok actual)) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.trackedReturn
    session table selected definition environment items contents extraFuel resolved bound body evaluated

/-- The one new slot after binding witnesses the actual returned identity. -/
theorem trackedFresh (session : Session) (table : CodeTable) (selected : Selected)
    (definition : Core.Closure.Dispatch.Definition Body selected.closure.code.layout)
    (environment : Core.Closure.Call.Environment selected.closure.code.layout)
    (items : List (TupleItem selected.closure.code.layout)) (head : Element) (tail : List Element) (extraFuel : Nat)
    (resolved : Core.Closure.Dispatch.resolve table selected.closure.code = .ok definition)
    (bound : Core.Closure.Dispatch.bindDefinition selected.closure definition (selected.site.actuals.map Value.int)
      session.heap = .ok environment)
    (body : definition.body = .ret (.trackedTuple items false))
    (evaluated : evalTupleContentsIn session.globals environment.1 environment.2 items = .ok (head :: tail)) :
    let observed := runSelected session table (extraFuel + 6) selected
    let object : Core.Module.TupleDispatch.Object := ⟨some environment.1.next, head :: tail⟩
    observed.inner = some (.ok (.tupleObject object)) ∧
      observed.heap = (environment.1.allocate (.tuple (head :: tail))).2 ∧
      observed.heap.tupleWitness? object = some .allocated :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.trackedFresh
    session table selected definition environment items head tail extraFuel resolved bound body evaluated

/-- This comparison is reached only on a successful inner return. It uses
its actual identity, the reached heap, and the nonallocating literal. -/
theorem settle_compared (selected : Selected) (globals : GlobalLookup) (events : List Event) (heap : Heap)
    (actual expected : Value) (comparison : Core.Closure.TupleEquality.Comparison)
    (evaluated : selected.site.readExpected globals heap = .ok expected)
    (compared : selected.site.compare heap actual expected = .ok comparison) :
    let helper : HelperObservation := ⟨selected.helper, actual, expected, comparison⟩
    settle selected globals events (.finished heap (.ok actual)) =
      ⟨helper.result, heap, events, some (.ok actual), some helper⟩ := by
  simp [settle, evaluated, compared]

theorem settle_returnValue (selected : Selected) (globals : GlobalLookup) (events : List Event) (heap : Heap)
    (actual : Value) :
    let observed := settle selected globals events (.finished heap (.ok actual))
    observed.heap = heap ∧ observed.inner = some (.ok actual) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.settle_returnValue
    selected globals events heap actual

theorem settle_raised (selected : Selected) (globals : GlobalLookup) (events : List Event) (heap : Heap)
    (error : Core.Closure.RuntimeError) :
    settle selected globals events (.finished heap (.error error)) =
      ⟨.error (.raised error), heap, events, some (.error error), none⟩ := rfl

theorem settle_fault (selected : Selected) (globals : GlobalLookup) (events : List Event) (heap : Heap)
    (stack : Core.Closure.Executor.Stack) (fault : Fault) :
    settle selected globals events (.faulted heap stack fault) =
      ⟨.error (.executorFault fault), heap, events, none, none⟩ := rfl

theorem settle_cutoff (selected : Selected) (globals : GlobalLookup) (events : List Event) (heap : Heap)
    (stack : Core.Closure.Executor.Stack) (result : Except Core.Closure.RuntimeError Value) :
    settle selected globals events (.delivering heap stack result) =
      ⟨.error .cutoff, heap, events, none, none⟩ := rfl

theorem expectation_value (globals : GlobalLookup) (heap : Core.Closure.Finite.HeapTable) (expected : List Int) :
    expectation globals heap.project expected = .ok (.tuple (expected.map Element.int)) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.expectation_value globals heap expected

/-- All events, failures and reached heaps agree, including limited fuel. -/
theorem publishedFinite_project (session : Session) (rows : Core.Closure.Finite.Executor.CodeRows)
    (heap : Core.Closure.Finite.HeapTable) (fuel : Nat) (name : String) (fn : TopFunction) (site : Site) :
    (runPublishedFinite session rows heap fuel name fn site).1 =
      runPublished { session with heap := heap.project } rows.project fuel name fn site :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.publishedFinite_project
    session rows heap fuel name fn site

/-- The guarded helper observation is the actual legacy helper result. On
inequality the Seeded `AssertionError` carries the full two-tuple payload. -/
theorem seededResult_of_compare (heap : Heap) (descriptor : Helper) (object : Core.Module.TupleDispatch.Object)
    (expected : List Element) (comparison : Core.Closure.TupleEquality.Comparison)
    (compared : Core.Closure.TupleEquality.compare heap (.tupleObject object) (.tuple expected) = .ok comparison) :
    (⟨descriptor, .tupleObject object, .tuple expected, comparison⟩ : HelperObservation).seededResult =
      Core.Module.SeededCall.invoke (.helper .assertEqual) [.tupleObject object, .returnedTuple expected] :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.seededResult_of_compare
    heap descriptor object expected comparison compared

theorem seededResult_of_compareNested (heap : Heap) (descriptor : Helper)
    (object : Core.Module.TupleDispatch.Object) (expected : List Element)
    (comparison : Core.Closure.TupleEquality.Comparison)
    (compared : Core.Closure.TupleEquality.compareNested heap (.tupleObject object) (.tuple expected) = .ok comparison) :
    (⟨descriptor, .tupleObject object, .tuple expected, comparison⟩ : HelperObservation).seededResult =
      Core.Module.SeededCall.invoke (.helper .assertEqual) [.tupleObject object, .returnedTuple expected] :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.seededResult_of_compareNested
    heap descriptor object expected comparison compared

theorem settleSeeded_two (space : Namespace) (site : Site) (heap : Heap) (events : List Event)
    (helper : HelperObservation) :
    (settleSeeded space site ⟨helper.result, heap, events, some (.ok helper.actual), some helper⟩).1.calls =
      [⟨site.inner, ⟨.ok (Seeded.seededValue helper.actual), none⟩⟩, ⟨site.outer, ⟨helper.seededResult, none⟩⟩] := rfl

theorem settleSeeded_innerError (space : Namespace) (site : Site) (heap : Heap) (events : List Event)
    (error : Core.Closure.RuntimeError) :
    (settleSeeded space site ⟨.error (.raised error), heap, events, some (.error error), none⟩).1.calls =
      [⟨site.inner, ⟨.error (Seeded.callbackError (Seeded.applyGlobalWrites space heap) error), none⟩⟩] := rfl

theorem settleSeeded_unsettled (space : Namespace) (site : Site) (heap : Heap) (events : List Event) (stop : Stop) :
    (settleSeeded space site ⟨.error stop, heap, events, none, none⟩).1.calls = [] := rfl

theorem runSeeded_checked (space : Namespace) (context : Seeded.CallContext) (site : Site) (selected : Selected)
    (ambient : context.frameBuiltins = none)
    (prepared : select (seededLookup space) context.table
      (context.savedPublished.filter (fun closure => !decide (closure ∈ context.published))) site = .ok selected) :
    runSeeded space context site = settleSeeded space site
      (runSelected (Seeded.callbackSession space context.heap) context.table context.fuel selected) := by
  simp [runSeeded, ambient, prepared]

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality
