module
public import Silmaril.Wasm.V1.SOS.ImportFamily.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyAdmission
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyCoreAdmission
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyHistory
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNative
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyFinite
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyModels
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
open Silmaril.Wasm.Execution.Runtime

theorem zero_schedule (schedule : List (Fin 0)) : schedule = [] := by
  cases schedule with
  | nil => rfl
  | cons i rest => exact Fin.elim0 i

theorem zero_native_instantiation (host : NativeHost 0) :
    V1.Execution.Instantiation host (input 0) (sourceModule (by decide : Bound 0) []) (supplied 0)
      (prepared (by decide : Bound 0) []).store (moduleInstance 0) (.values []) :=
  native_instantiation_of_outcome (by intro i; exact Fin.elim0 i) (.values .initial) rfl

theorem zero_finish (host : Silmaril.Wasm.Execution.Core.HostSemantics (Fin 0)) :
    Silmaril.Wasm.Execution.Core.Entry.Finishes .spec host (entry (by decide : Bound 0) [])
      (done (store (by decide : Bound 0) []) (.values [])) (.values []) :=
  finishes_of_outcome (R := fun _ _ _ _ => False) (by intro i; exact Fin.elim0 i)
    (by intro i; exact Fin.elim0 i) (.values .initial) rfl

theorem zero_function : function (by decide : Bound 0) [] = NopFamily.function 0 := rfl

theorem one_function : function (by decide : Bound 1) [⟨0, by decide⟩] = CallerStart.function := rfl

theorem two_function (schedule : List Bool) :
    function (by decide : Bound 2) (schedule.map boolToken) = CallSchedule.function schedule := by
  have he : ∀ b, index (by decide : Bound 2) (boolToken b) = CallSchedule.index b := by intro b; cases b <;> rfl
  simp [function, CallSchedule.function, List.map_map, Function.comp_def, he]

theorem mixed_tokens_distinct : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ ∧
    (⟨2, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ ∧ (⟨0, by decide⟩ : Fin 3) ≠ ⟨1, by decide⟩ := by decide

theorem native_mixed_word_history : NativeHistory (runtimeHost wordReply) threeBound mixed []
    [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3]
    (nativeBump ⟨0, by decide⟩ (nativeBump ⟨1, by decide⟩ (nativeBump ⟨2, by decide⟩
      (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store)))) := by
  have h₁ : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0]
      (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store) := .values .initial ⟨rfl, rfl⟩
  have h₂ : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201]
      (nativeBump ⟨2, by decide⟩ (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store)) := .values h₁ ⟨rfl, rfl⟩
  have h₃ : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨0, by decide⟩] [.int .i32 0, .int .i32 201, .int .i32 102]
      (nativeBump ⟨1, by decide⟩ (nativeBump ⟨2, by decide⟩ (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store))) := .values h₂ ⟨rfl, rfl⟩
  exact .values h₃ ⟨rfl, rfl⟩

theorem native_mixed_word_frame : V1.Execution.Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
    (nativeResultFrame (nativeBump ⟨0, by decide⟩ (nativeBump ⟨1, by decide⟩ (nativeBump ⟨2, by decide⟩
      (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store))))
      (.values [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3])) :=
  native_outcome_frame (runtime_lookup wordReply threeBound mixed) (.values native_mixed_word_history)

theorem native_mixed_token2_seen :
    V1.Execution.Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
      (nativeWrap (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store)
        (V1.Execution.values [.int .i32 0] ++ .invoke (address (⟨2, by decide⟩ : Fin 3)) :: nativeCalls threeBound [⟨1, by decide⟩, ⟨0, by decide⟩])) := by
  have hp : NativeHistory (runtimeHost wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0]
      (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store) := .values .initial ⟨rfl, rfl⟩
  apply (native_history_reached (runtime_lookup wordReply threeBound mixed) hp).trans
  apply Relation.ReflTransGen.single
  exact CallNative.generic_call_step _ (nativeFrame 3) _ _ (index threeBound ⟨2, by decide⟩) _ (module_lookup threeBound ⟨2, by decide⟩)

theorem native_mixed_token2_reply :
    (nativeBump (⟨0, by decide⟩ : Fin 3) (prepared threeBound mixed).store).globals = [global (⟨0, by decide⟩ : Fin 3)] ∧
    runtimeHost wordReply (⟨2, by decide⟩ : Fin 3) (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store) []
      (.returned (nativeBump ⟨2, by decide⟩ (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store)) (.values [.int .i32 201])) := ⟨rfl, rfl, rfl⟩

theorem mixed_word_history : History (updatingReplies wordReply) threeBound mixed []
    [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3]
    (bump ⟨0, by decide⟩ (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))))) := by
  have h₁ : History (updatingReplies wordReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0]
      (bump ⟨0, by decide⟩ (store threeBound mixed)) := .values .initial ⟨rfl, rfl⟩
  have h₂ : History (updatingReplies wordReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201]
      (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))) := .values h₁ ⟨rfl, rfl⟩
  have h₃ : History (updatingReplies wordReply) threeBound mixed [⟨0, by decide⟩] [.int .i32 0, .int .i32 201, .int .i32 102]
      (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) := .values h₂ ⟨rfl, rfl⟩
  exact .values h₃ ⟨rfl, rfl⟩

theorem mixed_word_frame : Silmaril.Wasm.Execution.Core.Steps .spec (updatingHost wordReply) (entry threeBound mixed)
    (resultFrame (bump ⟨0, by decide⟩ (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))))
      (.values [.int .i32 0, .int .i32 201, .int .i32 102, .int .i32 3])) :=
  outcome_frame (updating_adequate wordReply threeBound mixed) (updating_lookup wordReply threeBound mixed) (.values mixed_word_history)

theorem native_mixed_trap : V1.Execution.Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed) (supplied 3)
    (nativeBump ⟨1, by decide⟩ (nativeBump ⟨2, by decide⟩ (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store))) (moduleInstance 3) .trap := by
  have h₁ : NativeHistory (runtimeHost thirdTrapReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0]
      (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store) := .values .initial ⟨rfl, rfl⟩
  have h₂ : NativeHistory (runtimeHost thirdTrapReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201]
      (nativeBump ⟨2, by decide⟩ (nativeBump ⟨0, by decide⟩ (prepared threeBound mixed).store)) := .values h₁ ⟨rfl, rfl⟩
  exact native_instantiation_of_outcome (runtime_lookup thirdTrapReply threeBound mixed) (.trap h₂ ⟨rfl, rfl⟩) trivial

theorem mixed_trap_finish : Silmaril.Wasm.Execution.Core.Entry.Finishes .spec (updatingHost thirdTrapReply) (entry threeBound mixed)
    (done (bump ⟨1, by decide⟩ (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed)))) .trap) .trap := by
  have h₁ : History (updatingReplies thirdTrapReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0]
      (bump ⟨0, by decide⟩ (store threeBound mixed)) := .values .initial ⟨rfl, rfl⟩
  have h₂ : History (updatingReplies thirdTrapReply) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201]
      (bump ⟨2, by decide⟩ (bump ⟨0, by decide⟩ (store threeBound mixed))) := .values h₁ ⟨rfl, rfl⟩
  exact finishes_of_outcome (updating_adequate thirdTrapReply threeBound mixed) (updating_lookup thirdTrapReply threeBound mixed) (.trap h₂ ⟨rfl, rfl⟩) trivial

/-- Final cleanup does not consult any function identity, even if all are deleted. -/
theorem final_deletion {k : Nat} (hk : Bound k) (i : Fin k) :
    V1.Execution.Instantiation deletingHost (input k) (sourceModule hk [i]) (supplied k)
      {(prepared hk [i]).store with funcs := []} (moduleInstance k) (.values []) := by
  have hl : NativeLookup deletingHost hk [i] := native_lookup_of_after (by
    intro current next remaining p s q t hp hh
    have hn := segment_remaining_le hp
    change (current :: next :: remaining).length ≤ [i].length at hn
    simp only [List.length_cons, List.length_nil] at hn
    omega)
  exact native_instantiation_of_outcome hl (.values (.values .initial ⟨rfl, rfl⟩)) rfl
end Silmaril.Wasm.V1.SOS.ImportFamily.Proofs
