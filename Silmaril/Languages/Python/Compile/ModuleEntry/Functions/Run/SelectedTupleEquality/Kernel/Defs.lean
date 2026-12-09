module

public import Silmaril.Languages.Python.Core.Module.Functions.Defs
public import Silmaril.Languages.Python.Core.Closure.TupleEquality.Defs
public import Silmaril.Languages.Python.Core.Closure.Call.IntegerKeywords.Defs

/-! # Shared selected tuple-helper call and terminal comparison -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

open Core.Closure (Heap Value Function Frame Layout)
open Core.Closure.Executor (CodeTable Body Event Fault)
open Core.Module.Functions (Session)
open Core.Module.TupleDispatch (Element)

structure Site where
  outer : String
  inner : String
  actuals : List Int
  expected : List Int
  nestedExpected : Option (List Element) := none
  keywordActuals : Option Core.Closure.Call.IntegerKeywords.Actuals := none

/-- Definition-side projection of the shared integer-suffix profile. -/
def savedDiscardProfile {layout : Layout} (definition : Core.Closure.Dispatch.Definition Body layout) : Bool :=
  match definition.savedPositionals with
  | none => false
  | some saved => !definition.collectPositionals && saved.integerSuffixProfile

/-- The scoped continuation supports the checked fresh return, not an
arbitrary saved-default body, collector, or closure. -/
def returnProfile {layout : Layout} (definition : Core.Closure.Dispatch.Definition Body layout) : Bool :=
  savedDiscardProfile definition && !definition.exactNullary && layout.owned == 0 && layout.captures == 0 &&
    (match definition.body with
    | .ret (.trackedTuple items false) =>
      !items.isEmpty && decide (items.length ≤ 3) && items.all (fun | .read (.local _) => true | _ => false)
    | _ => false)

/-- The mixed lambda actually returns one read of its collector slot in a
fresh bounded display. This does not accept arbitrary saved-collector bodies. -/
def collectorReturnProfile {layout : Layout} (definition : Core.Closure.Dispatch.Definition Body layout) : Bool :=
  definition.collectPositionals && !definition.exactNullary && layout.owned == 0 && layout.captures == 0 &&
    (definition.savedPositionals.bind Core.Closure.Call.PositionalDefaults.collectorFixed?).isSome &&
    (match definition.parameters.slots.getLast?, definition.body with
    | some (.local collector), .ret (.trackedTuple items false) =>
      decide (items.length ≤ 3) && items.all (fun | .read (.local _) => true | _ => false) &&
        items.countP (fun | .read (.local index) => index == collector | _ => false) == 1
    | _, _ => false)

inductive Stop where
  | raised (error : Core.Closure.RuntimeError)
  | unsupported
  | publicationFault (error : Core.Closure.Dispatch.Failure)
  | executorFault (error : Fault)
  | cutoff
  deriving Repr

inductive Helper where
  | assertEqual
  deriving DecidableEq, Repr

structure Selected where
  site : Site
  helper : Helper
  closure : Function

def completeKeywordActuals? {layout : Layout} (definition : Core.Closure.Dispatch.Definition Body layout)
    (actuals : Core.Closure.Call.IntegerKeywords.Actuals) : Option (List Int) := do
  let names ← definition.fixedNames
  unless names.length = definition.parameters.slots.length ∧ names.length ≤ 3 do none
  let saved ← definition.savedPositionals
  let defaults ← saved.values.mapM fun | .int n => some n | _ => none
  Core.Closure.Call.IntegerKeywords.prepare? names defaults actuals

/-- Do not replace a present nonmatching value with a stock helper. The
inner lookup is reached only after the selected descriptor was recognized. -/
def select (lookup : String → Except Stop Value) (table : CodeTable) (published : List Function)
    (site : Site) : Except Stop Selected := do
  let .assertEqualHelper ← lookup site.outer | throw .unsupported
  let .function closure ← lookup site.inner | throw .unsupported
  unless closure ∈ published ∧ closure.closureTuple.isNone do throw .unsupported
  let .ok definition := Core.Closure.Dispatch.resolve table closure.code | throw .unsupported
  match site.nestedExpected with
  | none =>
    unless returnProfile definition do throw .unsupported
    unless site.actuals.length ≤ 3 ∧ 0 < site.expected.length ∧ site.expected.length ≤ 3 do throw .unsupported
  | some expected =>
    unless collectorReturnProfile definition && decide (site.actuals.length ≤ 4) &&
        Core.Closure.TupleEquality.nestedLiteralProfile expected do throw .unsupported
  match site.keywordActuals with
  | none => return ⟨site, .assertEqual, closure⟩
  | some named =>
    unless site.nestedExpected.isNone do throw .unsupported
    let some full := completeKeywordActuals? definition named | throw .unsupported
    return ⟨{ site with actuals := full }, .assertEqual, closure⟩

/-- An unselected keyword site cannot run the positional fallback. Preserve
missing-name priority within the selected descriptor shape, without forging
an argument error or inventing a receipt. -/
def Site.unselectedKeyword (site : Site) (lookup : String → Except Stop Value) : Stop :=
  match lookup site.outer with
  | .error stop => stop
  | .ok .assertEqualHelper => match lookup site.inner with
    | .error stop => stop
    | .ok _ => .unsupported
  | .ok _ => .unsupported

def ordinaryLookup (session : Session) (name : String) : Except Stop Value :=
  (session.heap.lookupGlobal session.globals name).elim (.error (.raised (.nameError name))) .ok

/-- The returned values are those supplied to the reached helper, not
integer lists converted back into new tuple objects. -/
structure HelperObservation where
  descriptor : Helper
  actual : Value
  expected : Value
  comparison : Core.Closure.TupleEquality.Comparison

def HelperObservation.result (observation : HelperObservation) : Except Stop Unit :=
  match observation.comparison with
  | .equal => .ok ()
  | .unequal .. | .nestedUnequal .. =>
    match observation.actual, observation.expected with
    | .tupleObject actual, .tuple expected => .error (.raised (.raisedInstance (.assertionTuplePair actual expected)))
    | _, _ => .error (.executorFault .unsupportedEqualityOperands)

structure Observation where
  completion : Except Stop Unit
  heap : Heap
  events : List Event := []
  inner : Option (Except Core.Closure.RuntimeError Value) := none
  helper : Option HelperObservation := none

/-- A settled comparison may preserve adjacency only after success, with
no invocation writes to the module namespace. The next site must independently
check both live operands and the original descriptor again. -/
def Observation.retainsPublication (observed : Observation) : Bool :=
  match observed.completion, observed.helper with
  | .ok (), some _ => observed.heap.globalWrites.isEmpty
  | _, _ => false

def SelectionFailure (heap : Heap) (stop : Stop) : Observation := ⟨.error stop, heap, [], none, none⟩

def expectation (globals : Core.Closure.Executor.GlobalLookup) (heap : Heap) (items : List Int) : Except Core.Closure.Failure Value :=
  let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  Core.Closure.Executor.evalArgumentTupleIn globals heap frame (items.map fun n => .literal (.int n))

def Site.readExpected (site : Site) (globals : Core.Closure.Executor.GlobalLookup) (heap : Heap) :
    Except Core.Closure.Failure Value :=
  match site.nestedExpected with
  | none => expectation globals heap site.expected
  | some contents => .ok (.tuple contents)

def Site.compare (site : Site) (heap : Heap) (actual expected : Value) :
    Except Core.Closure.Failure Core.Closure.TupleEquality.Comparison :=
  if site.nestedExpected.isSome then Core.Closure.TupleEquality.compareNested heap actual expected
  else Core.Closure.TupleEquality.compare heap actual expected

/-- A suspended, faulted or Python-error return never evaluates the
expectation. An unsupported comparison isn't a helper observation. -/
def settle (selected : Selected) (globals : Core.Closure.Executor.GlobalLookup) (events : List Event) : Core.Closure.Executor.State → Observation
  | .finished heap (.ok actual) =>
    match selected.site.readExpected globals heap with
    | .error _ => ⟨.error (.executorFault .unsupportedEqualityOperands), heap, events, some (.ok actual), none⟩
    | .ok expected =>
      match selected.site.compare heap actual expected with
      | .error _ => ⟨.error (.executorFault .unsupportedEqualityOperands), heap, events, some (.ok actual), none⟩
      | .ok comparison =>
        let helper : HelperObservation := ⟨selected.helper, actual, expected, comparison⟩
        ⟨helper.result, heap, events, some (.ok actual), some helper⟩
  | .finished heap (.error error) => ⟨.error (.raised error), heap, events, some (.error error), none⟩
  | .faulted heap _ fault => ⟨.error (.executorFault fault), heap, events, none, none⟩
  | .running heap .. | .delivering heap .. | .receiving heap .. => ⟨.error .cutoff, heap, events, none, none⟩

def callerFrame : Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩

def callerBody (selected : Selected) : Body ⟨1, 0, 0⟩ :=
  let slot : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
  .call slot (.literal (.function selected.closure))
    (selected.site.actuals.map fun n => .literal (.int n)) (.ret (.read slot))

def runSelected (session : Session) (table : CodeTable) (fuel : Nat) (selected : Selected) : Observation :=
  let (events, reached) := Core.Closure.Executor.runPrefixWith table session.globals session.classBuilder fuel
    (.running session.heap callerFrame (callerBody selected) [])
  settle selected session.globals events reached

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality
