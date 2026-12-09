module
public import Silmaril.Wasm.V1.SOS.ImportBindings.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportBindings.Admission
import Silmaril.Proofs.Wasm.V1.SOS.ImportBindings.Execution
import Silmaril.Proofs.Wasm.V1.SOS.ImportBindings.Models
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportBindings.Proofs
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution

theorem first_word_history (b : Bindings 2 4) : History b (runtimeHost wordReply) fourBound schedule [1, 0] [word b 0 0] (first b) :=
  .values (q := [word b 0 0]) .initial ⟨rfl, rfl⟩

theorem middle_pending (b : Bindings 2 4) : Steps (runtimeHost wordReply) (NoStart.initial (prepared b fourBound schedule))
    (pending b fourBound 1 [0] [word b 0 0] (first b)) :=
  pending_reached (runtime_lookup b wordReply fourBound schedule) (first_word_history b)

theorem middle_lookup (b : Bindings 2 4) : (first b).funcs[(b.slot 1).val]? = some (.host ⟨[], []⟩ (token b 1)) :=
  runtime_lookup b wordReply fourBound schedule _ _ _ _ (first_word_history b)

theorem middle_return (b : Bindings 2 4) : Step (runtimeHost wordReply)
    (pending b fourBound 1 [0] [word b 0 0] (first b))
    (body b fourBound [0] [word b 0 0, word b 1 1] (second b)) :=
  pending_return b fourBound 1 [0] [word b 0 0] [word b 1 1] (first b) (second b) (middle_lookup b) ⟨rfl, rfl⟩

theorem word_history (b : Bindings 2 4) : History b (runtimeHost wordReply) fourBound schedule [] (raw b) (third b) :=
  .values (q := [word b 0 2]) (.values (q := [word b 1 1]) (first_word_history b) ⟨rfl, rfl⟩) ⟨rfl, rfl⟩

theorem word_frame (b : Bindings 2 4) : Steps (runtimeHost wordReply) (NoStart.initial (prepared b fourBound schedule))
    (nativeResultFrame (third b) (.values (raw b))) := history_frame (runtime_lookup b wordReply fourBound schedule) (word_history b)

theorem success (b : Bindings 2 4) : Instantiation (runtimeHost emptyReply) (input b) (sourceModule b fourBound schedule)
    (supplied 4) (third b) (moduleInstance 4) (.values []) := empty_instantiation b fourBound schedule

/-- The identity binding run IS the old installed sparse-schedule family, not a new theorem about indices. -/
theorem identity_prepared : prepared identityBindings fourBound schedule = ImportFamily.prepared fourBound (physical sparse schedule) := rfl

theorem same_physical_module : sourceModule sparse fourBound schedule = sourceModule identityBindings fourBound schedule := rfl

theorem exact_stores : (third sparse).globals.map GlobalInst.value = [.int .i32 10, .int .i32 11, .int .i32 10] ∧
    (third identityBindings).globals.map GlobalInst.value = [.int .i32 13, .int .i32 10, .int .i32 13] ∧
    (third sparse).funcs = (seed sparse).funcs ∧ (third identityBindings).funcs = (seed identityBindings).funcs := ⟨rfl, rfl, rfl, rfl⟩

theorem exact_raw : raw sparse = [.int .i32 0, .int .i32 101, .int .i32 2] ∧
    raw identityBindings = [.int .i32 300, .int .i32 1, .int .i32 302] := ⟨rfl, rfl⟩

theorem input_not_identity : input sparse ≠ ImportFamily.input 4 := by
  intro he
  have hf := congrArg (fun s : NativeStore 4 => s.funcs[3]?) he
  change (some (.host ⟨[], []⟩ (0 : Fin 4)) : Option (FuncInst V1.Func (Fin 4))) = some (.host ⟨[], []⟩ (3 : Fin 4)) at hf
  have ht := congrArg Fin.val (FuncInst.host.inj (Option.some.inj hf)).2
  change 0 = 3 at ht
  omega

theorem fillers : Filler sparse 1 ∧ Filler sparse 2 ∧
    (seed sparse).funcs[1]? = some (.host ⟨[], []⟩ (2 : Fin 4)) ∧
    (seed sparse).funcs[2]? = some (.host ⟨[], []⟩ (3 : Fin 4)) :=
  ⟨by unfold Filler; decide, by unfold Filler; decide, prepared_lookup sparse fourBound schedule 1, prepared_lookup sparse fourBound schedule 2⟩
end Silmaril.Wasm.V1.SOS.ImportBindings.Proofs
