module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Defs

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Proofs
open Core.Module.SeededCall (Namespace)
open Core.Closure Core.Closure.Executor Core.Closure.Executor.ClassStatement

 theorem prefix_sound {table : CodeTable} {globals : GlobalLookup} {fuel source events final}
    (derivation : Prefix table globals fuel source events final) :
    runPrefixWith table globals .stock fuel source = (events, final) := by
  induction derivation with
  | zero => rfl
  | @stopped fuel state blocked =>
    have h : advanceWith table globals .stock state = none := by
      cases eqn : advanceWith table globals .stock state with
      | none => rfl
      | some pair => exact False.elim (blocked pair.1 pair.2 (stepWith_iff.mpr eqn))
    simp [runPrefixWith, h]
  | step edge rest ih => simp [runPrefixWith, stepWith_iff.mp edge, ih]

 theorem prefix_complete (table : CodeTable) (globals : GlobalLookup) (fuel : Nat) (source : Core.Closure.Executor.State) :
    Prefix table globals fuel source (runPrefixWith table globals .stock fuel source).1
      (runPrefixWith table globals .stock fuel source).2 := by
  induction fuel generalizing source with
  | zero => exact .zero source
  | succ fuel ih =>
    cases h : advanceWith table globals .stock source with
    | none =>
      simp only [runPrefixWith, h]
      exact .stopped (by intro label next edge; have := stepWith_iff.mp edge; simp [h] at this)
    | some pair =>
      simpa only [runPrefixWith, h] using Prefix.step (stepWith_iff.mpr h) (ih pair.2)

theorem invoke_rejected_iff (table : CodeTable) (globals : GlobalLookup) (phase : Phase)
    (fuel : Nat) (heap : Heap) (body : Body Layout₀) (events : List Event)
    (error : RuntimeError) (finalHeap : Heap) :
    invokeOrdinary table globals phase fuel heap body =
      (events, .error (.rejected phase (.defined error)) finalHeap) ↔
    Prefix table globals fuel (.running heap frame body []) events (.finished finalHeap (.error error)) := by
  have equivalence : ∀ log state,
      Prefix table globals fuel (.running heap frame body []) log state ↔
        runPrefixWith table globals .stock fuel (.running heap frame body []) = (log, state) :=
    fun _ _ => ⟨prefix_sound, fun h => by simpa only [h] using prefix_complete table globals fuel (.running heap frame body [])⟩
  unfold invokeOrdinary
  generalize h : runPrefixWith table globals .stock fuel (.running heap frame body []) = reached
  rcases reached with ⟨log, state⟩
  rw [equivalence, h]
  cases state <;> simp [settleState]
  case finished heap result => cases result <;> simp [and_comm]

 theorem allocation_rejection {space : Namespace} {context : CallContext} {plan : Plan}
    (checkedPrefix : CheckedPrefix space context plan) {events : List Event} {error : RuntimeError} {heap : Heap}
    (derivation : RejectsAllocation space context plan checkedPrefix events error heap) :
    runPreparedClass space context plan = (events, .error (.rejected .allocate (.defined error)) heap) := by
  cases derivation with
  | reached run =>
    obtain ⟨object, captured⟩ := checkedPrefix.captured
    have prepareRun := prefix_sound checkedPrefix.prepareRun
    have allocateRun := prefix_sound run
    simp only [captured] at prepareRun allocateRun
    have checked := checkedPrefix.checked
    have body := checkedPrefix.body
    have allocate := checkedPrefix.allocate
    simp only [Preparation.ordinary] at body allocate
    unfold runPreparedClass
    rw [captured]
    dsimp only
    unfold runWith
    rw [checkedPrefix.header]
    simp only [liftResult, Reached.next, List.nil_append]
    simp only [invokeOrdinary, prepareRun, settleState]
    simp only [liftCheck, withHeap, Preparation.ordinary, id_eq, checked, liftResult]
    rw [body]
    dsimp only
    rw [allocate]
    simp only [allocateRun]
    simp

/-- Caller classification uses the reached heap and captured dictionary, not
an ambient stock dictionary. No binding is produced on rejection. -/
theorem caller_rejection {space : Namespace} {context : CallContext} {plan : Plan}
    (checkedPrefix : CheckedPrefix space context plan) {events : List Event} {error : RuntimeError} {heap : Heap}
    (derivation : RejectsAllocation space context plan checkedPrefix events error heap)
    (object : Core.Module.Dictionary.Object) (captured : context.frameBuiltins = some object)
    (visible : events.isEmpty = false) :
    observeClassStatement space context plan =
      (⟨.error (.ofCall (capturedCallbackError (applyGlobalWrites space heap) object heap error)), [], none⟩, heap) := by
  simp [observeClassStatement, allocation_rejection checkedPrefix derivation, captured, visible]

theorem caller_stops {scope : Source.Scope} {space : Namespace} {context : CallContext} {plan : Plan}
    (checkedPrefix : CheckedPrefix space context plan) {events : List Event} {error : RuntimeError} {heap : Heap}
    (derivation : RejectsAllocation space context plan checkedPrefix events error heap)
    (object : Core.Module.Dictionary.Object) (captured : context.frameBuiltins = some object)
    (visible : events.isEmpty = false) (tail : List (Instruction scope)) (lists : Core.Module.ListHeap) :
    runInstructionsIn space context (.preparedClass plan :: tail) lists =
      ⟨applyGlobalWrites space heap,
        .error (.ofCall (capturedCallbackError (applyGlobalWrites space heap) object heap error)),
        [], heap.clearGlobalWrites, lists⟩ := by
  simp [runInstructionsIn, effectWithLists, effect, caller_rejection checkedPrefix derivation object captured visible,
    finishGlobalWrites, Effect.reachedNamespace]
  rfl

/-- Compiled entry is restricted to an initial checked prepared-class
instruction. Earlier source execution is not erased or replayed by this lemma. -/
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
        [], heap.clearGlobalWrites, lists⟩ := by
  obtain ⟨tail, entry⟩ := entry
  simpa only [runWithFrameBuiltins, runInstructions, entry] using
    caller_stops checkedPrefix derivation object rfl visible tail lists

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Proofs
