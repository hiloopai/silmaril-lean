module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Native
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Positive
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
open ImportFamily ImportFamilyTransport ImportFamilyFinite ImportFamilyDivergence
open Silmaril.Wasm.Execution.Runtime

theorem wrong_token_enabled_native :
    runtimeDHost wordReply atOneOne (⟨1, by decide⟩ : Fin 3) nativeFirst [] .diverged ∧
    ¬ runtimeDHost wordReply atOneOne (⟨2, by decide⟩ : Fin 3) nativeFirst [] .diverged := by
  refine ⟨Or.inr ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro (⟨_, he⟩ | ⟨_, _, hd⟩)
  · cases he
  · exact (by decide : (2 : Nat) ≠ 1) hd.1

/-- OTHER-token LOCAL self-step at the same genuinely reached store, NOT the scheduled token2 prefix step. -/
theorem wrong_other_local_step :
    V1.Execution.Step (runtimeDHost wordReply atOneOne)
      (nativeParked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst)
      (nativeParked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) :=
  host_divergence_step _ _ _ _ rfl wrong_token_enabled_native.1

/-- Global exclusion is transported actual InfiniteTrace necessity plus the Core rank, not local blocking. -/
theorem wrong_token_no_native_divergence :
    ¬ V1.Execution.InstantiationDiverges (runtimeDHost wordReply atOneOne) (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  fun h => wrong_token_not_reached ((model_divergence_iff wordReply atOneOne threeBound mixed).mp h)

theorem word_no_supported_outcome {k : Nat} (hk : Bound k) (schedule : List (Fin k)) (hne : schedule ≠ [])
    {t : Silmaril.Wasm.Execution.Core.Store (Fin k)} {r : NativeResult}
    (ho : Outcome (updatingReplies wordReply) schedule (store hk schedule) t r) (hv : CallerStart.VoidResult r) : False := by
  obtain ⟨p, rfl, hlen⟩ := word_outcome_values ho
  change p = [] at hv
  subst p
  cases schedule with
  | nil => exact hne rfl
  | cons i rest => simp at hlen

theorem wrong_token_observations :
    V1.Execution.behavioursOf (runtimeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed)) = ∅ := by
  have ht : ¬ ∃ t, Outcome (updatingReplies wordReply) mixed (store threeBound mixed) t .trap := by
    rintro ⟨t, hh⟩
    exact word_no_supported_outcome threeBound mixed (by decide) hh trivial
  have hv : ¬ ∃ t, Outcome (updatingReplies wordReply) mixed (store threeBound mixed) t (.values []) := by
    rintro ⟨t, hh⟩
    exact word_no_supported_outcome threeBound mixed (by decide) hh rfl
  ext b
  rw [model_native_cases wordReply atOneOne threeBound mixed b]
  simp [ht, hv, wrong_token_not_reached]

theorem final_no_native_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ V1.Execution.InstantiationDiverges (runtimeDHost reply (finalOnly schedule)) (input k) (sourceModule hk schedule) (supplied k) :=
  fun h => final_not_reached reply hk schedule ((model_divergence_iff reply (finalOnly schedule) hk schedule).mp h)

theorem final_native_observations {k : Nat} (hk : Bound k) (schedule : List (Fin k)) :
    V1.Execution.behavioursOf (runtimeDHost emptyReply (finalOnly schedule)) (NoStart.initial (prepared hk schedule)) = {.returns []} := by
  ext b
  rw [empty_observation_iff (finalOnly schedule) hk schedule b]
  simp [final_not_reached emptyReply hk schedule]

theorem final_inhabited_native :
    NativeHistory (runtimeDHost emptyReply (finalOnly mixed)) threeBound mixed [] [] nativeFinal ∧
    V1.Execution.Instantiation (runtimeDHost emptyReply (finalOnly mixed)) (input 3) (sourceModule threeBound mixed) (supplied 3) nativeFinal (moduleInstance 3) (.values []) ∧
    runtimeDHost emptyReply (finalOnly mixed) (⟨1, by decide⟩ : Fin 3) nativeFinal [] .diverged := by
  have hn : NativeHistory (runtimeDHost emptyReply (finalOnly mixed)) threeBound mixed [] [] nativeFinal :=
    model_history_embed emptyReply (finalOnly mixed) (native_count_history threeBound mixed)
  exact ⟨hn, native_instantiation_of_outcome (model_lookup emptyReply (finalOnly mixed) threeBound mixed) (.values hn) rfl,
    Or.inr ⟨rfl, rfl, rfl⟩⟩

theorem post_trap_no_native_divergence :
    ¬ V1.Execution.InstantiationDiverges (runtimeDHost thirdTrapReply postTrapOnly) (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  fun h => post_trap_not_reached ((model_divergence_iff thirdTrapReply postTrapOnly threeBound mixed).mp h)

theorem post_trap_inhabited_native :
    V1.Execution.Instantiation (runtimeDHost thirdTrapReply postTrapOnly) (input 3) (sourceModule threeBound mixed) (supplied 3) nativeTrap (moduleInstance 3) .trap ∧
    runtimeDHost thirdTrapReply postTrapOnly (⟨0, by decide⟩ : Fin 3) nativeTrap [] .diverged := by
  have h₁ : NativeHistory (runtimeDHost thirdTrapReply postTrapOnly) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst :=
    .values .initial (Or.inl ⟨rfl, rfl⟩)
  have h₂ : NativeHistory (runtimeDHost thirdTrapReply postTrapOnly) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nativeSecond :=
    .values h₁ (Or.inl ⟨rfl, rfl⟩)
  exact ⟨native_instantiation_of_outcome (model_lookup thirdTrapReply postTrapOnly threeBound mixed) (.trap h₂ (Or.inl ⟨rfl, rfl⟩)) trivial,
    Or.inr ⟨rfl, rfl, rfl⟩⟩

theorem post_trap_no_values_outcome : ¬ ∃ t, Outcome (updatingReplies thirdTrapReply) mixed (store threeBound mixed) t (.values []) := by
  rintro ⟨t, hh⟩
  cases hh with
  | values hp =>
    have hc := updating_history_count thirdTrapReply hp
    have hb := third_trap_history_count hp
    have hl : mixed.length = 4 := rfl
    simp only [List.length_nil, Nat.add_zero] at hc
    omega

theorem post_trap_native_observations :
    V1.Execution.behavioursOf (runtimeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed)) = {.traps} := by
  have ht : ∃ t, Outcome (updatingReplies thirdTrapReply) mixed (store threeBound mixed) t .trap := ⟨_, post_trap_outcome⟩
  ext b
  rw [model_native_cases thirdTrapReply postTrapOnly threeBound mixed b]
  simp [ht, post_trap_no_values_outcome, post_trap_not_reached]
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
