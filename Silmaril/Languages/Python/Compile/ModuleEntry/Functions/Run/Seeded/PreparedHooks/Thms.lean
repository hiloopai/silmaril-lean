module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks
open Core.Module.SeededCall (Namespace)
open Core.Closure Core.Closure.Executor Core.Closure.Executor.ClassStatement

/-- Both directions at the bounded hook-execution boundary, with exact events
and residual state, including fault and exhaustion states. -/
theorem prefix_iff {table : CodeTable} {globals : GlobalLookup} {fuel source events final} :
    Prefix table globals fuel source events final ↔
      runPrefixWith table globals .stock fuel source = (events, final) :=
  ⟨Proofs.prefix_sound, fun h => by simpa only [h] using Proofs.prefix_complete table globals fuel source⟩

theorem invoke_rejected_iff (table : CodeTable) (globals : GlobalLookup) (phase : Phase)
    (fuel : Nat) (heap : Heap) (body : Body Layout₀) (events : List Event)
    (error : RuntimeError) (finalHeap : Heap) :
    invokeOrdinary table globals phase fuel heap body =
      (events, .error (.rejected phase (.defined error)) finalHeap) ↔
    Prefix table globals fuel (.running heap frame body []) events (.finished finalHeap (.error error)) :=
  Proofs.invoke_rejected_iff table globals phase fuel heap body events error finalHeap

/-- Independent allocation-hook rejection implies the actual captured runner
observation. The successful checkedPrefix service checks remain explicit hypotheses. -/
theorem allocation_rejection {space : Namespace} {context : CallContext} {plan : Plan}
    (checkedPrefix : CheckedPrefix space context plan) {events : List Event} {error : RuntimeError} {heap : Heap}
    (derivation : RejectsAllocation space context plan checkedPrefix events error heap) :
    runPreparedClass space context plan = (events, .error (.rejected .allocate (.defined error)) heap) :=
  Proofs.allocation_rejection checkedPrefix derivation

theorem caller_stops {scope : Source.Scope} {space : Namespace} {context : CallContext} {plan : Plan}
    (checkedPrefix : CheckedPrefix space context plan) {events : List Event} {error : RuntimeError} {heap : Heap}
    (derivation : RejectsAllocation space context plan checkedPrefix events error heap)
    (object : Core.Module.Dictionary.Object) (captured : context.frameBuiltins = some object)
    (visible : events.isEmpty = false) (tail : List (Instruction scope)) (lists : Core.Module.ListHeap) :
    runInstructionsIn space context (.preparedClass plan :: tail) lists =
      ⟨applyGlobalWrites space heap,
        .error (.ofCall (capturedCallbackError (applyGlobalWrites space heap) object heap error)),
        [], heap.clearGlobalWrites, lists⟩ :=
  Proofs.caller_stops checkedPrefix derivation object captured visible tail lists

/-- With no explicit global writes, every prior module binding survives the
rejected statement. In particular no class destination is newly published. -/
theorem prior_bindings {scope : Source.Scope} {space : Namespace} {context : CallContext} {plan : Plan}
    (checkedPrefix : CheckedPrefix space context plan) {events : List Event} {error : RuntimeError} {heap : Heap}
    (derivation : RejectsAllocation space context plan checkedPrefix events error heap)
    (object : Core.Module.Dictionary.Object) (captured : context.frameBuiltins = some object)
    (visible : events.isEmpty = false) (tail : List (Instruction scope)) (lists : Core.Module.ListHeap)
    (writes : heap.globalWrites = []) :
    (runInstructionsIn space context (.preparedClass plan :: tail) lists).residual = space := by
  rw [caller_stops checkedPrefix derivation object captured visible tail lists]
  simp [applyGlobalWrites, writes]

theorem compiled_entry {source : Source.Module} (compiled : Compiled source)
    (space : Namespace) (initial : Heap) (object : Core.Module.Dictionary.Object)
    (budget : Nat) (lists : Core.Module.ListHeap) (plan : Plan)
    (entry : ∃ tail, compiled.instructions = .preparedClass plan :: tail)
    (checkedPrefix : CheckedPrefix space
      { table := compiled.table, heap := initial, fuel := budget, frameBuiltins := some object } plan)
    {events : List Event} {error : RuntimeError} {heap : Heap}
    (derivation : RejectsAllocation space
      { table := compiled.table, heap := initial, fuel := budget, frameBuiltins := some object }
      plan checkedPrefix events error heap) (visible : events.isEmpty = false) :
    runWithFrameBuiltins space compiled initial object budget lists =
      ⟨applyGlobalWrites space heap,
        .error (.ofCall (capturedCallbackError (applyGlobalWrites space heap) object heap error)),
        [], heap.clearGlobalWrites, lists⟩ :=
  Proofs.compiled_entry compiled space initial object budget lists plan entry checkedPrefix derivation visible

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks
