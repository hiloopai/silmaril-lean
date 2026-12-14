module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix
open Core.Module.SeededCall (Namespace)
open Core.Closure (Heap)
open Core.Closure.Executor.ClassStatement (Plan)

/-- Prefix composition retains the actual full context and ordered calls. -/
theorem append_run {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {instructions : List (Instruction scope)} {finalSpace : Namespace} {finalContext : CallContext}
    {calls : List CallEvent} (steps : Steps space context instructions finalSpace finalContext calls)
    (tail : List (Instruction scope)) (lists : Core.Module.ListHeap) :
    runInstructionsIn space context (instructions ++ tail) lists =
      { runInstructionsIn finalSpace finalContext tail lists with
        calls := calls ++ (runInstructionsIn finalSpace finalContext tail lists).calls } :=
  Proofs.append_run steps tail lists

/-- Prefix service execution changes the heap, not captured lookup, code table,
fuel, or publication metadata. -/
theorem context_stable {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {instructions : List (Instruction scope)} {finalSpace : Namespace} {finalContext : CallContext}
    {calls : List CallEvent} (steps : Steps space context instructions finalSpace finalContext calls) :
    finalContext = { context with heap := finalContext.heap } :=
  Proofs.context_stable steps

/-- A reached prepared-hook rejection after actual preceding instructions. -/
theorem prepared_rejection {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {instructions : List (Instruction scope)} {finalSpace : Namespace} {finalContext : CallContext}
    {calls : List CallEvent} (steps : Steps space context instructions finalSpace finalContext calls)
    (plan : Plan) (checked : CheckedPrefix finalSpace finalContext plan)
    {events : List Core.Closure.Executor.Event} {error : Core.Closure.RuntimeError} {heap : Heap}
    (rejects : RejectsAllocation finalSpace finalContext plan checked events error heap)
    (object : Core.Module.Dictionary.Object) (captured : finalContext.frameBuiltins = some object)
    (visible : events.isEmpty = false) (tail : List (Instruction scope)) (lists : Core.Module.ListHeap) :
    runInstructionsIn space context (instructions ++ .preparedClass plan :: tail) lists =
      ⟨applyGlobalWrites finalSpace heap,
        .error (.ofCall (capturedCallbackError (applyGlobalWrites finalSpace heap) object heap error)),
        calls, heap.clearGlobalWrites, lists⟩ :=
  Proofs.prepared_rejection steps plan checked rejects object captured visible tail lists

/-- Actual compiled entry with a certified preceding class-body prefix. The
compiler-output decomposition is an explicit proof obligation, not evaluation. -/
theorem compiled_rejection {source : Source.Module} (compiled : Compiled source)
    (space : Namespace) (initial : Heap) (object : Core.Module.Dictionary.Object) (budget : Nat)
    (before tail : List (Instruction compiled.checked.tree.scope)) (plan : Plan)
    (entry : compiled.instructions = before ++ .preparedClass plan :: tail)
    {finalSpace : Namespace} {finalContext : CallContext} {calls : List CallEvent}
    (steps : Steps space { table := compiled.table, heap := initial, fuel := budget, frameBuiltins := some object }
      before finalSpace finalContext calls)
    (checked : CheckedPrefix finalSpace finalContext plan)
    {events : List Core.Closure.Executor.Event} {error : Core.Closure.RuntimeError} {heap : Heap}
    (rejects : RejectsAllocation finalSpace finalContext plan checked events error heap)
    (visible : events.isEmpty = false) (lists : Core.Module.ListHeap) :
    runWithFrameBuiltins space compiled initial object budget lists =
      ⟨applyGlobalWrites finalSpace heap,
        .error (.ofCall (capturedCallbackError (applyGlobalWrites finalSpace heap) object heap error)),
        calls, heap.clearGlobalWrites, lists⟩ :=
  Proofs.compiled_rejection compiled space initial object budget before tail plan entry steps checked rejects visible lists

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix
