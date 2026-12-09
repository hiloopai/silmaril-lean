module
public import Silmaril.Wasm.V1.SOS.ImportAddresses.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddresses.Admission
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddresses.Execution
import Silmaril.Proofs.Wasm.V1.SOS.ImportAddresses.Models
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportAddresses.Proofs
open ImportFamily Silmaril.Wasm.Execution.Runtime V1.Execution

theorem head_pending (a : Layout 2 4 6) : Steps (runtimeHost wordReply)
    (NoStart.initial (prepared a ImportBindings.fourBound schedule)) (pending a ImportBindings.fourBound 0 [1, 0] [] (seed a)) :=
  pending_reached (runtime_lookup a wordReply _ _) .initial

theorem head_return (a : Layout 2 4 6) : Step (runtimeHost wordReply)
    (pending a ImportBindings.fourBound 0 [1, 0] [] (seed a))
    (body a ImportBindings.fourBound [1, 0] [word a 0 0] (first a)) :=
  pending_return a _ 0 [1, 0] [] [word a 0 0] (seed a) (first a)
    (prepared_lookup a _ _ (a.location (a.slot 0))) ⟨rfl, rfl⟩

theorem first_history (a : Layout 2 4 6) : History a (runtimeHost wordReply) ImportBindings.fourBound schedule [1, 0] [word a 0 0] (first a) :=
  .values (q := [word a 0 0]) .initial ⟨rfl, rfl⟩

theorem middle_pending (a : Layout 2 4 6) : Steps (runtimeHost wordReply) (NoStart.initial (prepared a ImportBindings.fourBound schedule))
    (pending a ImportBindings.fourBound 1 [0] [word a 0 0] (first a)) :=
  pending_reached (runtime_lookup a wordReply _ _) (first_history a)

theorem middle_return (a : Layout 2 4 6) : Step (runtimeHost wordReply)
    (pending a ImportBindings.fourBound 1 [0] [word a 0 0] (first a))
    (body a ImportBindings.fourBound [0] [word a 0 0, word a 1 1] (second a)) :=
  pending_return a _ 1 [0] [word a 0 0] [word a 1 1] (first a) (second a)
    (runtime_lookup a wordReply _ _ _ _ _ _ (first_history a)) ⟨rfl, rfl⟩

theorem word_history (a : Layout 2 4 6) : History a (runtimeHost wordReply) ImportBindings.fourBound schedule [] (raw a) (third a) :=
  .values (q := [word a 0 2]) (.values (q := [word a 1 1]) (first_history a) ⟨rfl, rfl⟩) ⟨rfl, rfl⟩

theorem word_frame (a : Layout 2 4 6) : Steps (runtimeHost wordReply) (NoStart.initial (prepared a ImportBindings.fourBound schedule))
    (resultFrame a (third a) (raw a)) := history_frame (runtime_lookup a wordReply _ _) (word_history a)

theorem success (a : Layout 2 4 6) : Instantiation (runtimeHost emptyReply) (input a) (sourceModule a ImportBindings.fourBound schedule)
    (supplied a) (third a) (inst a) (.values []) := empty_instantiation a _ schedule

theorem unused_addresses : Unused exampleLayout 0 ∧ Unused exampleLayout 3 ∧
    (seed exampleLayout).funcs[0]? = some (.host ⟨[], []⟩ (2 : Fin 6)) ∧
    (seed exampleLayout).funcs[3]? = some (.host ⟨[], []⟩ (5 : Fin 6)) :=
  ⟨by unfold Unused; decide, by unfold Unused; decide,
    prepared_lookup exampleLayout _ _ 0, prepared_lookup exampleLayout _ _ 3⟩

theorem exact_stores : (first exampleLayout).globals.map GlobalInst.value = [.int .i32 14] ∧
    (second exampleLayout).globals.map GlobalInst.value = [.int .i32 14, .int .i32 10] ∧
    (third exampleLayout).globals.map GlobalInst.value = [.int .i32 14, .int .i32 10, .int .i32 14] ∧
    (third exampleLayout).funcs = (seed exampleLayout).funcs := ⟨rfl, rfl, rfl, rfl⟩

theorem exact_raw : raw exampleLayout = [.int .i32 400, .int .i32 1, .int .i32 402] := rfl
end Silmaril.Wasm.V1.SOS.ImportAddresses.Proofs
