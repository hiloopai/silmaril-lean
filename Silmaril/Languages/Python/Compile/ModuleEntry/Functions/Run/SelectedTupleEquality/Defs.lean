module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs

/-! Standalone probes and the Seeded adapter for the shared selected call. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality

open Core.Closure (Heap)
open Core.Closure.Executor (CodeTable)
open Core.Module.Functions (Session TopFunction)
open Core.Module.SeededCall (Namespace)

/-- Standalone probes perform a publication themselves. Module dispatch uses
its own already-reached publication instead. -/
def runPublished (session : Session) (table : CodeTable) (fuel : Nat) (name : String) (function : TopFunction)
    (site : Site) : Observation :=
  match session.publish table name function with
  | .error failure => SelectionFailure session.heap (.publicationFault failure)
  | .ok reached =>
    match select (ordinaryLookup reached) table [function.closure] site with
    | .error failure => SelectionFailure reached.heap failure
    | .ok selected => runSelected reached table fuel selected

open Core.Closure.Finite (HeapTable)

def runSelectedFinite (session : Session) (rows : Core.Closure.Finite.Executor.CodeRows)
    (heap : HeapTable) (fuel : Nat) (selected : Selected) : Observation × Core.Closure.Finite.Executor.State :=
  let (events, reached) := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder fuel
    (.running ⟨heap, callerFrame⟩ (callerBody selected) [])
  (settle selected session.globals events reached.project, reached)

def runPublishedFinite (session : Session) (rows : Core.Closure.Finite.Executor.CodeRows) (heap : HeapTable)
    (fuel : Nat) (name : String) (function : TopFunction) (site : Site) :
    Observation × Option Core.Closure.Finite.Executor.State :=
  let session := { session with heap := heap.project }
  match session.publish rows.project name function with
  | .error failure => (SelectionFailure session.heap (.publicationFault failure), none)
  | .ok reached =>
    match select (ordinaryLookup reached) rows.project [function.closure] site with
    | .error failure => (SelectionFailure reached.heap failure, none)
    | .ok selected =>
      let (observed, finite) := runSelectedFinite reached rows heap fuel selected
      (observed, some finite)

/-- Use the existing positive same-run saved ledger. No frame builtins,
fixed or escaped descriptor acquires a new call route. -/
def runSeeded (space : Namespace) (context : Seeded.CallContext) (site : Site) : Seeded.Effect × Heap :=
  let observed := if context.frameBuiltins.isSome then SelectionFailure context.heap .unsupported else
    match select (seededLookup space) context.table
        (context.savedPublished.filter (fun closure => closure ∉ context.published)) site with
    | .error failure => SelectionFailure context.heap failure
    | .ok selected => runSelected (Seeded.callbackSession space context.heap) context.table context.fuel selected
  settleSeeded space site observed

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality
