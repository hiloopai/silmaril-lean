module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Execution.Defs

/-! A bounded exception expectation over the live saved-default tuple closure.
The descriptor and arguments are selected before entering the ordinary binder. -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedCallback

open Core.Closure (ExceptionClass Function Heap Value)
open Core.Closure.Executor (Body CodeTable)
open Core.Closure.Finite.Executor (CodeRows)
open Core.Module.Functions (Operand Session)
open SelectedTupleEquality (Active Stop callerFrame finiteHeap returnProfile)

structure Site where
  outer : String
  expected : String
  callback : String
  actuals : List Operand

structure Selected where
  diagnostic : Option String
  expected : ExceptionClass
  closure : Function
  actuals : List Value
  callback : String

def readActual (lookup : String → Except Stop Value) : Operand → Except Stop Value
  | .readGlobal name => lookup name
  | .literal (.int n) => .ok (.int n)
  | _ => .error .unsupported

/-- A mismatch to the helper is left to the caller's usual dispatch. Once
selected, the actual names are read in order before checking their values. -/
def select (lookup : String → Except Stop Value) (table : CodeTable)
    (published : Function) (site : Site) (diagnostic : Option String) : Except Stop Selected := do
  let expected ← lookup site.expected
  let callback ← lookup site.callback
  let actuals ← site.actuals.mapM (readActual lookup)
  let .exceptionClass kind := expected | throw .unsupported
  let .function closure := callback | throw .unsupported
  unless closure = published ∧ closure.closureTuple.isNone do throw .unsupported
  let definition ← (Core.Closure.Dispatch.resolve table closure.code).mapError Stop.publicationFault
  unless (returnProfile definition || SelectedTupleEquality.collectorReturnProfile definition) &&
      decide (actuals.length ≤ 4) &&
      actuals.all (fun | .int _ => true | _ => false) do throw .unsupported
  return ⟨diagnostic, kind, closure, actuals, site.callback⟩

/-- Call the selected descriptor with the original operand values. In
particular no arity check runs ahead of the executor's saved-default binder. -/
def Selected.body (selected : Selected) : Body ⟨1, 0, 0⟩ :=
  let slot : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
  .call slot (.literal (.function selected.closure)) (selected.actuals.map .literal) (.ret (.read slot))

def Selected.start (selected : Selected) (heap : Heap) : Option CodeRows → Active
  | none => .ordinary (.running heap callerFrame selected.body [])
  | some rows => .finite rows (.running ⟨finiteHeap heap, callerFrame⟩ selected.body [])

def Selected.settle (selected : Selected) (heap : Heap) (result : Except Core.Closure.RuntimeError Value) :
    EStateM.Result Core.Closure.Failure Heap Value :=
  Core.Closure.Executor.settleNativeExpectation [selected.expected] selected.diagnostic
    (Core.Closure.Executor.withHeap heap (result.mapError .defined))

/-- A normally completed exception helper has caught a delivered Python
exception. Only that terminal state can hand off its existing witness.
Inspect the raw write log and live descriptor before module settlement
replays and clears the log. -/
def Selected.retainsPublication (selected : Selected) (globals : Core.Closure.Executor.GlobalLookup) :
    Core.Closure.Executor.State → Bool
  | .finished heap (.error error) =>
    (Core.Closure.matchingExceptionClass [selected.expected] error.classify).isSome && heap.globalWrites.isEmpty &&
      (match heap.lookupGlobal globals selected.callback with
        | some (.function live) => decide (live = selected.closure)
        | _ => false)
  | _ => false

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedCallback
