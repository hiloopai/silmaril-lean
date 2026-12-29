module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Thms

/-! Small controls for the #9637 boundary, not a replay of its entire source.
The captured dictionary has no `type`; a module binding must still win.
These controls do not certify the prefix service checks for testclasses3.py.
-/
@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Examples
open Core.Module.SeededCall (Namespace)
open Core.Closure Core.Closure.Executor Core.Closure.Executor.ClassStatement

/-- The reached heap is arbitrary: prior writes/namespace entries are not
reconstructed or discarded by the missing-name transition. -/
theorem missing_name (table : CodeTable) (globals : GlobalLookup) (heap : Heap)
    (name : String) (missing : heap.lookupGlobal globals name = none) :
    Prefix table globals 2 (.running heap frame (.ret (.readGlobal name)) [])
      [.complete (.error (.nameError name))] (.finished heap (.error (.nameError name))) := by
  simpa only [fail, Option.toList_none, Option.toList_some, List.nil_append, List.append_nil] using
    Prefix.step (StepWith.retError (EvaluatesIn.globalMissing missing))
      (Prefix.step (StepWith.complete heap (.error (.nameError name)))
        (Prefix.zero (.finished heap (.error (.nameError name)))))

/-- All hook phases classify the same reached name fault at their own phase,
not as a fuel cutoff or an error in the enclosing class body. -/
theorem phase_classification (table : CodeTable) (globals : GlobalLookup) (heap : Heap)
    (missing : heap.lookupGlobal globals "type" = none) (phase : Phase) :
    invokeOrdinary table globals phase 2 heap (.ret (.readGlobal "type")) =
      ([.complete (.error (.nameError "type"))], .error (.rejected phase (.defined (.nameError "type"))) heap) :=
  (invoke_rejected_iff ..).mpr (missing_name table globals heap "type" missing)

def capture : Core.Module.Dictionary.Object × Heap :=
  let (id, heap) := Heap.empty.allocate (namespaceDictionaryData [])
  (⟨id.address⟩, heap)

def space : Namespace := ⟨[], [("type", .stockTypeClass)]⟩
def context : CallContext :=
  { table := fun _ => none, fuel := 1000, heap := capture.2, frameBuiltins := some capture.1 }

/-- A stock fallback in the module is not injected into the captured frame. -/
theorem captured_missing : capture.2.lookupGlobal (generatorGlobals space context) "type" = none := rfl

/-- A genuine module global shadows the captured dictionary. -/
theorem global_shadowing : capture.2.lookupGlobal (generatorGlobals (space.bindGlobal "type" (.int 17)) context) "type" =
    some (.int 17) := rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.PreparedHooks.Examples
