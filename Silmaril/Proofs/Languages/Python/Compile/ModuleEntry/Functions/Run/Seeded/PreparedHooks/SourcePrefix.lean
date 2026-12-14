module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix.Proofs
open Core.Module.SeededCall (Namespace)
open Core.Closure (Heap)
open Core.Closure.Executor.ClassStatement (Plan)

theorem append_run {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {instructions : List (Instruction scope)} {finalSpace : Namespace} {finalContext : CallContext}
    {calls : List CallEvent} (steps : Steps space context instructions finalSpace finalContext calls)
    (tail : List (Instruction scope)) (lists : Core.Module.ListHeap) :
    runInstructionsIn space context (instructions ++ tail) lists =
      { runInstructionsIn finalSpace finalContext tail lists with
        calls := calls ++ (runInstructionsIn finalSpace finalContext tail lists).calls } := by
  induction steps with
  | nil => simp
  | @classBody space context body item heap binding rest finalSpace finalContext calls effect accepted steps ih =>
    simp only [List.cons_append, runInstructionsIn, effectWithLists, Seeded.effect, effect, accepted,
      carriedAdjacent?, Option.bind_eq_bind, Option.bind_none]
    rw [ih]
    simp [List.append_assoc]

theorem context_stable {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {instructions : List (Instruction scope)} {finalSpace : Namespace} {finalContext : CallContext}
    {calls : List CallEvent} (steps : Steps space context instructions finalSpace finalContext calls) :
    finalContext = { context with heap := finalContext.heap } := by
  induction steps with
  | nil => rfl
  | classBody _ _ _ ih => exact ih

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
        calls, heap.clearGlobalWrites, lists⟩ := by
  rw [append_run steps, caller_stops checked rejects object captured visible tail lists]
  simp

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
        calls, heap.clearGlobalWrites, lists⟩ := by
  have captured : finalContext.frameBuiltins = some object := by rw [context_stable steps]
  simpa only [runWithFrameBuiltins, runInstructions, entry] using
    prepared_rejection steps plan checked rejects object captured visible tail lists

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.SourcePrefix.Proofs
