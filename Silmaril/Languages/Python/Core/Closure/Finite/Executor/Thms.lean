module

public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Finite.Executor.Correspondence

public section

namespace Silmaril.Languages.Python.Core.Closure.Finite.Executor

open Closure.Executor (Event GlobalLookup Preparation evalListSliceChain)
open Semantics.Operational

/-- The explicit frame witness, result and reached writes agree in the two
heap presentations, including source errors after builtin insertion. -/
theorem invokeStockExecWith_project (heap : HeapTable) (callerBuiltins : Option Core.Module.Dictionary.Object)
    (arguments : List Value) :
    Try.mapReached HeapTable.project
        (Closure.Executor.invokeStockExecWith preparation heap callerBuiltins some arguments) =
      Closure.Executor.invokeStockExecWith .ordinary heap.project callerBuiltins some arguments :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.invokeStockExecWith_project heap callerBuiltins arguments

open Closure.Executor.KeywordCollector (prepareWith) in
/-- The keyword mapping has the same reference, ordered entries and
reached failure in the ordinary and finite heap presentations. -/
theorem prepareKeywordCollector_project (heap : HeapTable) (read : Heap → String → Except Failure Value)
    (inputs : List (String × Core.Module.Dictionary.Argument)) :
    Try.mapReached HeapTable.project (prepareWith preparation (fun h => read h.project) inputs heap) =
      prepareWith Preparation.ordinary read inputs heap.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.prepareKeywordCollector_project heap read inputs

open Closure.Executor.KeywordCollector (prepareFixedWith) in
theorem prepareFixedKeywordCollector_project (heap : HeapTable)
    (signature : Call.FixedKeywordCollector.Signature) (actuals : Call.FixedKeywordCollector.Actuals) :
    Try.mapReached HeapTable.project (prepareFixedWith preparation heap signature actuals) =
      prepareFixedWith Preparation.ordinary heap.project signature actuals :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.prepareFixedKeywordCollector_project heap signature actuals

/-- The finite executor projects the complete chain, including any lists
allocated before a false comparison or error. -/
theorem listSliceChain_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (plan : Closure.ListSlice.Chain) (heap : HeapTable) :
    Try.mapReached HeapTable.project (evalListSliceChain preparation globals frame plan heap) =
      evalListSliceChain Preparation.ordinary globals frame plan heap.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.listSliceChain_project globals frame plan heap

/-- The finite split operand projects both its fresh list and the reached
heap on an empty-separator error. -/
theorem textRsplit_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (plan : Core.Text.Rsplit.Plan) (heap : HeapTable) :
    Try.mapReached HeapTable.project ((.textRsplit plan : Closure.Executor.Operand layout).evalWith
      preparation globals frame heap) = (.textRsplit plan : Closure.Executor.Operand layout).prepareIn
        globals heap.project frame :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.textRsplit_project globals frame plan heap

/-- Ordered list reads, allocation and all reached failures project for a
list-pair tuple operand. The existing try-rule projection lifts this result. -/
theorem listPairTuple_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (left right : Closure.Executor.Operand layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project ((.listPairTuple left right : Closure.Executor.Operand layout).evalWith
      preparation globals frame heap) = (.listPairTuple left right : Closure.Executor.Operand layout).prepareIn
        globals heap.project frame :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.listPairTuple_project globals frame left right heap

/-- Both successful reads and operand/profile failures project with the exact reached heap. -/
theorem tupleIndex_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (receiver index : Closure.Executor.Operand layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project ((.tupleIndex receiver index : Closure.Executor.Operand layout).evalWith
      preparation globals frame heap) = (.tupleIndex receiver index : Closure.Executor.Operand layout).prepareIn
        globals heap.project frame :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.tupleIndex_project globals frame receiver index heap

theorem evalTupleLen_project {layout : Layout} (globals : GlobalLookup) (frame : Frame layout)
    (callee actual : Closure.Executor.NameRead layout) (heap : HeapTable) :
    Try.mapReached HeapTable.project (Closure.Executor.evalTupleLen preparation globals frame callee actual heap) =
      Closure.Executor.evalTupleLen .ordinary globals frame callee actual heap.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.evalTupleLen_project globals frame callee actual heap

theorem advanceWith_project (rows : CodeRows) (globals : GlobalLookup) (builder : Class.Builder)
    (source : State) :
    (advanceWith rows globals builder source).map Transition.project =
      Closure.Executor.advanceWith rows.project globals builder source.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.advanceWith_project rows globals builder source

/-- A finite step computes the exact Core label and full projected state,
including the residual heap, saved stack and current control. -/
theorem advanceIn_project (rows : CodeRows) (globals : GlobalLookup) (source : State) :
    (advanceIn rows globals source).map Transition.project =
      Closure.Executor.advanceIn rows.project globals source.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.advanceIn_project rows globals source

theorem advanceIn_none_iff (rows : CodeRows) (globals : GlobalLookup) (source : State) :
    advanceIn rows globals source = none ↔ Closure.Executor.advanceIn rows.project globals source.project = none := by
  rw [← advanceIn_project rows globals source]
  cases advanceIn rows globals source <;> simp

theorem observes_iff (source : State) (result : Result) :
    Closure.Executor.observes source.project result ↔ source.completion? = some result := by
  cases source <;> simp [State.project, Closure.Executor.observes, State.completion?]

theorem projectionIn (rows : CodeRows) (globals : GlobalLookup) :
    Projection (presentedIn rows globals) (semanticIn rows.project globals) State.project id :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.projectionIn rows globals

theorem stepIn_iff {rows : CodeRows} {globals : GlobalLookup} {source : State} {label : Option Event}
    {target : Closure.Executor.State} :
    (semanticIn rows.project globals).Tr source.project label target ↔
      ∃ successor, advanceIn rows globals source = some (label, successor) ∧ successor.project = target :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.stepIn_iff

/-- Recover each intermediate finite witness and preserve the entire
label sequence, including silent steps. -/
theorem executionIn_readback {rows : CodeRows} {globals : GlobalLookup} {source : State} {labels : List (Option Event)}
    {target : Closure.Executor.State} {states : List Closure.Executor.State}
    (run : (semanticIn rows.project globals).Execution source.project labels target states) :
    ∃ final witnesses, (presentedIn rows globals).Execution source labels final witnesses ∧
      witnesses.map State.project = states ∧ final.project = target :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.executionIn_readback run

theorem runPrefixWith_project (rows : CodeRows) (globals : GlobalLookup) (builder : Class.Builder)
    (fuel : Nat) (source : State) :
    let next := runPrefixWith rows globals builder fuel source
    (next.1, next.2.project) = Closure.Executor.runPrefixWith rows.project globals builder fuel source.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.runPrefixWith_project rows globals builder fuel source

theorem runClassStatement_project (rows : CodeRows) (globals : GlobalLookup) (builder : Class.Builder)
    (plan : Closure.Executor.ClassStatement.Plan) (fuel : Nat) (heap : HeapTable) :
    (runClassStatement rows globals builder plan fuel heap).project HeapTable.project =
      Closure.Executor.ClassStatement.run rows.project globals builder plan fuel heap.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.runClassStatement_project rows globals builder plan fuel heap

theorem runClassInit_project {layout : Layout} (rows : CodeRows) (globals : GlobalLookup)
    (frame : Frame layout) (input : Closure.Executor.ClassNew.Input) (receiver : Value) (fuel : Nat) (heap : HeapTable) :
    runClassInit rows globals frame input receiver fuel heap =
      Closure.Executor.ClassInit.run rows.project globals frame input receiver fuel heap.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.runClassInit_project rows globals frame input receiver fuel heap

theorem runClassNew_project {layout : Layout} (rows : CodeRows) (globals : GlobalLookup)
    (frame : Frame layout) (input : Closure.Executor.ClassNew.Input) (fuel : Nat) (heap : HeapTable) :
    runClassNew rows globals frame input fuel heap =
      Closure.Executor.ClassNew.run rows.project globals frame input fuel heap.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.runClassNew_project rows globals frame input fuel heap

theorem runClassPrepare_project {layout : Layout} (rows : CodeRows) (globals : GlobalLookup)
    (builder : Class.Builder) (frame : Frame layout) (header : Closure.Executor.ClassPrepare.Header layout)
    (fuel : Nat) (heap : HeapTable) :
    runClassPrepare rows globals builder frame header fuel heap =
      Closure.Executor.ClassPrepare.run rows.project globals builder frame header fuel heap.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.runClassPrepare_project rows globals builder frame header fuel heap

theorem runPrefixIn_project (rows : CodeRows) (globals : GlobalLookup) (fuel : Nat) (source : State) :
    let next := runPrefixIn rows globals fuel source
    (next.1, next.2.project) = Closure.Executor.runPrefixIn rows.project globals fuel source.project :=
  Proofs.Languages.Python.Core.Closure.Finite.Executor.runPrefixIn_project rows globals fuel source

theorem advance_project (rows : CodeRows) (source : State) :
    (advance rows source).map Transition.project = Closure.Executor.advance rows.project source.project :=
  advanceIn_project rows Closure.Executor.emptyGlobals source

theorem advance_none_iff (rows : CodeRows) (source : State) :
    advance rows source = none ↔ Closure.Executor.advance rows.project source.project = none :=
  advanceIn_none_iff rows Closure.Executor.emptyGlobals source

theorem projection (rows : CodeRows) : Projection (presented rows) (semantic rows.project) State.project id :=
  projectionIn rows Closure.Executor.emptyGlobals

theorem step_iff {rows : CodeRows} {source : State} {label : Option Event}
    {target : Closure.Executor.State} :
    (semantic rows.project).Tr source.project label target ↔
      ∃ successor, advance rows source = some (label, successor) ∧ successor.project = target :=
  stepIn_iff

theorem execution_readback {rows : CodeRows} {source : State} {labels : List (Option Event)}
    {target : Closure.Executor.State} {states : List Closure.Executor.State}
    (run : (semantic rows.project).Execution source.project labels target states) :
    ∃ final witnesses, (presented rows).Execution source labels final witnesses ∧
      witnesses.map State.project = states ∧ final.project = target :=
  executionIn_readback run

theorem runPrefix_project (rows : CodeRows) (fuel : Nat) (source : State) :
    let next := runPrefix rows fuel source
    (next.1, next.2.project) = Closure.Executor.runPrefix rows.project fuel source.project :=
  runPrefixIn_project rows Closure.Executor.emptyGlobals fuel source

end Silmaril.Languages.Python.Core.Closure.Finite.Executor
