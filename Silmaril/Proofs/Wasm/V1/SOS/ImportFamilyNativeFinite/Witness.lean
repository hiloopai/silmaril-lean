module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Local
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Cleanup
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Results
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Exact
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeFinite.Classification
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
open ImportFamily Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem word_raw_frame : Steps (runtimeHost wordReply) (NoStart.initial (prepared threeBound mixed))
    (nativeResultFrame fourth (.values rawFinal)) := native_mixed_word_frame

theorem raw_frame_blocked {k : Nat} {host : NativeHost k} {p : Values} (hne : p ≠ [])
    {s : NativeStore k} {d : V1.Execution.Config (Fin k)} : ¬ Step host (nativeResultFrame s (.values p)) d := by
  intro hs
  have hv := (frame_successor hs).1
  exact hne hv

theorem mixed_word_no_instantiation {t : NativeStore 3} {m : ModuleInst} {r : NativeResult} :
    ¬ Instantiation (runtimeHost wordReply) (input 3) (sourceModule threeBound mixed) (supplied 3) t m r :=
  word_no_instantiation (by decide)

theorem trap_middle_history : NativeHistory (runtimeHost thirdTrapReply) threeBound mixed
    [⟨1, by decide⟩, ⟨0, by decide⟩] rawPrefix second := by
  have h1 : NativeHistory (runtimeHost thirdTrapReply) threeBound mixed
      [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first := .values .initial ⟨rfl, rfl⟩
  exact .values h1 ⟨rfl, rfl⟩

theorem trap_middle_pending : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second) :=
  pending_prefix (actual_adequate _ _ _) (runtime_lookup thirdTrapReply threeBound mixed) trap_middle_history

/-- The actual native host step produces the trapped residue BEFORE any cleanup, with exact poststore. -/
theorem trap_raw_step : Step (runtimeHost thirdTrapReply)
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second)
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third) :=
  (parked_step_iff _ _ _ _ _ _ (runtime_lookup thirdTrapReply threeBound mixed _ _ _ _ trap_middle_history) _).mpr
    (.inr (.inl ⟨third, ⟨rfl, rfl⟩, rfl⟩))

theorem trap_raw_reached : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third) := trap_middle_pending.tail trap_raw_step

theorem trap_partial_prefix : Step (runtimeHost thirdTrapReply)
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third)
    (trapped [.int .i32 0] (nativeCalls threeBound [⟨0, by decide⟩]) third) :=
  trap_prefix_step _ _ [.int .i32 0] (.int .i32 201) _

theorem trap_partial_tail : Step (runtimeHost thirdTrapReply)
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third) (trapped rawPrefix [] third) :=
  trap_tail_step _ _ _ (.source (.call (index threeBound ⟨0, by decide⟩))) []

theorem trap_partial_prefix_reached : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (trapped [.int .i32 0] (nativeCalls threeBound [⟨0, by decide⟩]) third) := trap_raw_reached.tail trap_partial_prefix

theorem trap_partial_tail_reached : Steps (runtimeHost thirdTrapReply) (NoStart.initial (prepared threeBound mixed))
    (trapped rawPrefix [] third) := trap_raw_reached.tail trap_partial_tail

theorem trap_native_finish : Instantiation (runtimeHost thirdTrapReply) (input 3) (sourceModule threeBound mixed)
    (supplied 3) third (moduleInstance 3) .trap := native_mixed_trap

theorem trap_exact_policy : ResultPolicy (nativeReplies (runtimeHost thirdTrapReply)) threeBound mixed third .trap :=
  ((runtime_instantiation_iff thirdTrapReply threeBound mixed).mp trap_native_finish).2.1

theorem success_native_finish : Instantiation (runtimeHost emptyReply) (input 3) (sourceModule threeBound mixed)
    (supplied 3) fourth (moduleInstance 3) (.values []) := by
  have h1 : NativeHistory (runtimeHost emptyReply) threeBound mixed
      [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [] first := .values .initial ⟨rfl, rfl⟩
  have h2 : NativeHistory (runtimeHost emptyReply) threeBound mixed
      [⟨1, by decide⟩, ⟨0, by decide⟩] [] second := .values h1 ⟨rfl, rfl⟩
  have h3 : NativeHistory (runtimeHost emptyReply) threeBound mixed [⟨0, by decide⟩] [] third := .values h2 ⟨rfl, rfl⟩
  have h4 : NativeHistory (runtimeHost emptyReply) threeBound mixed [] [] fourth := .values h3 ⟨rfl, rfl⟩
  exact (runtime_instantiation_iff emptyReply threeBound mixed).mpr ⟨rfl, .values h4, rfl⟩

theorem word_middle_history : NativeHistory (runtimeHost wordReply) threeBound mixed
    [⟨1, by decide⟩, ⟨0, by decide⟩] rawPrefix second := by
  have h1 : NativeHistory (runtimeHost wordReply) threeBound mixed
      [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first := .values .initial ⟨rfl, rfl⟩
  exact .values h1 ⟨rfl, rfl⟩

theorem withD_raw_pending : Steps (withD (runtimeHost wordReply)) (NoStart.initial (prepared threeBound mixed))
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second) :=
  pending_prefix (withD_adequate _ _ _) (runtime_lookup wordReply threeBound mixed) word_middle_history

theorem withD_raw_self_step : Step (withD (runtimeHost wordReply))
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second)
    (parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second) :=
  (parked_step_iff _ _ _ _ _ _ (runtime_lookup wordReply threeBound mixed _ _ _ _ word_middle_history) _).mpr
    (.inr (.inr ⟨.inr ⟨rfl, rfl⟩, rfl⟩))

theorem withD_raw_delay_classified : ∃ c : Control 3,
    parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second = config threeBound mixed c ∧
      Admitted (nativeReplies (runtimeHost wordReply)) threeBound mixed c :=
  reachable (withD_adequate _ _ _) (runtime_lookup wordReply threeBound mixed) (withD_raw_pending.tail withD_raw_self_step)

theorem withD_no_supported_finish {t : NativeStore 3} {m : ModuleInst} {r : NativeResult} :
    ¬ Instantiation (withD (runtimeHost wordReply)) (input 3) (sourceModule threeBound mixed) (supplied 3) t m r := by
  rw [withD_instantiation_iff (runtime_lookup wordReply threeBound mixed)]
  exact mixed_word_no_instantiation

theorem stores_exact : third.globals = [global (⟨0, by decide⟩ : Fin 3), global (⟨2, by decide⟩ : Fin 3), global (⟨1, by decide⟩ : Fin 3)] ∧
    fourth.globals = [global (⟨0, by decide⟩ : Fin 3), global (⟨2, by decide⟩ : Fin 3), global (⟨1, by decide⟩ : Fin 3), global (⟨0, by decide⟩ : Fin 3)] := ⟨rfl, rfl⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeFinite.Proofs
