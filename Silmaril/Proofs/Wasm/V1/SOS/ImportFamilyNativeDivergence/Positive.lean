module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Native
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeDivergence.Models
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
open ImportFamily ImportFamilyTransport ImportFamilyFinite ImportFamilyDivergence
open Silmaril.Wasm.Execution.Runtime

theorem native_middle_history (D : Fin 3 → Nat → Prop) :
    NativeHistory (runtimeDHost wordReply D) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst :=
  .values .initial (Or.inl ⟨rfl, rfl⟩)

theorem native_middle_pending (D : Fin 3 → Nat → Prop) :
    V1.Execution.Steps (runtimeDHost wordReply D) (NoStart.initial (prepared threeBound mixed))
      (nativeParked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) :=
  pending_prefix (model_lookup wordReply D threeBound mixed) (native_middle_history D)

theorem native_middle_store_and_D : nativeFirst.globals = [global (⟨0, by decide⟩ : Fin 3)] ∧
    runtimeDHost wordReply atTwoOne (⟨2, by decide⟩ : Fin 3) nativeFirst [] .diverged := ⟨rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem native_middle_infinite_suffix :
    V1.Execution.Diverges (runtimeDHost wordReply atTwoOne)
      (nativeParked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] nativeFirst) :=
  site_divergence (model_lookup wordReply atTwoOne threeBound mixed) (native_middle_history atTwoOne) native_middle_store_and_D.2

theorem native_middle_divergence :
    V1.Execution.InstantiationDiverges (runtimeDHost wordReply atTwoOne) (input 3) (sourceModule threeBound mixed) (supplied 3) :=
  native_of_reached (model_lookup wordReply atTwoOne threeBound mixed)
    ⟨_, _, _, _, native_middle_history atTwoOne, native_middle_store_and_D.2⟩

/-- Reply lifting produces nt; the independent D lift extends EXACTLY nt at next token1. -/
theorem chosen_reply_then_D {ns : NativeStore 3}
    (hn : NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns)
    (hrel : StoreRel ns mixedFirst) :
    ∃ nt, runtimeDHost wordReply atOneTwo (⟨2, by decide⟩ : Fin 3) ns [] (.returned nt (.values [.int .i32 201])) ∧
      NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt ∧
      StoreRel nt mixedSecond ∧ runtimeDHost wordReply atOneTwo (⟨1, by decide⟩ : Fin 3) nt [] .diverged := by
  obtain ⟨nt, hh, ht⟩ := model_reply_lift wordReply atOneTwo threeBound mixed ⟨2, by decide⟩ _ _ _
    (ImportFamilyTransport.mixed_first_history wordReply rfl) ns hn hrel (.values [.int .i32 201]) mixedSecond ⟨rfl, rfl⟩
  have hn' : NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt := .values hn hh
  exact ⟨nt, hh, hn', ht, model_D_lift wordReply atOneTwo threeBound mixed ⟨1, by decide⟩ _ _ _
    (mixed_second_history wordReply rfl rfl) nt hn' ht ⟨rfl, rfl⟩⟩

theorem chosen_reply_then_D_inhabited :
    ∃ ns nt, NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] ns ∧
      StoreRel ns mixedFirst ∧ runtimeDHost wordReply atOneTwo (⟨2, by decide⟩ : Fin 3) ns [] (.returned nt (.values [.int .i32 201])) ∧
      NativeHistory (runtimeDHost wordReply atOneTwo) threeBound mixed [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0, .int .i32 201] nt ∧
      StoreRel nt mixedSecond ∧ runtimeDHost wordReply atOneTwo (⟨1, by decide⟩ : Fin 3) nt [] .diverged := by
  obtain ⟨ns, hn, hrel⟩ := history_lift (model_reply_lift wordReply atOneTwo threeBound mixed) (ImportFamilyTransport.mixed_first_history wordReply rfl)
  obtain ⟨nt, hh, hn', ht, hd⟩ := chosen_reply_then_D hn hrel
  exact ⟨ns, nt, hn, hrel, hh, hn', ht, hd⟩

theorem empty_observation_iff {k : Nat} (D : Fin k → Nat → Prop) (hk : Bound k) (schedule : List (Fin k)) (b : Behaviour Value) :
    b ∈ V1.Execution.behavioursOf (runtimeDHost emptyReply D) (NoStart.initial (prepared hk schedule)) ↔
      b = .returns [] ∨ (b = .diverges ∧ ReachedD (updatingReplies emptyReply) (fun i s => D i s.globals.length) hk schedule) := by
  rw [model_native_cases emptyReply D hk schedule b]
  have ht : ¬ ∃ t, Outcome (updatingReplies emptyReply) schedule (store hk schedule) t .trap := by
    rintro ⟨t, hh⟩
    have he := ((empty_outcome_iff hk schedule t .trap).mp hh).2
    cases he
  have hv : ∃ t, Outcome (updatingReplies emptyReply) schedule (store hk schedule) t (.values []) := ⟨_, .values (count_history hk schedule)⟩
  simp only [ht, hv, false_and, true_and, false_or]
  exact or_congr Iff.rfl and_comm

theorem mixed_success_and_D :
    (∃ nt, V1.Execution.Instantiation (runtimeDHost emptyReply atTwoOne) (input 3) (sourceModule threeBound mixed) (supplied 3) nt (moduleInstance 3) (.values [])) ∧
    V1.Execution.InstantiationDiverges (runtimeDHost emptyReply atTwoOne) (input 3) (sourceModule threeBound mixed) (supplied 3) := by
  obtain ⟨nt, hn, _⟩ := native_of_core_outcome (model_reply_lift emptyReply atTwoOne threeBound mixed) (model_lookup emptyReply atTwoOne threeBound mixed)
    (.values (count_history threeBound mixed)) rfl
  refine ⟨⟨nt, hn⟩, native_of_reached (model_lookup emptyReply atTwoOne threeBound mixed) ?_⟩
  have hp : NativeHistory (runtimeDHost emptyReply atTwoOne) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [] nativeFirst := .values .initial (Or.inl ⟨rfl, rfl⟩)
  exact ⟨_, _, _, _, hp, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩

theorem mixed_success_D_observations :
    V1.Execution.behavioursOf (runtimeDHost emptyReply atTwoOne) (NoStart.initial (prepared threeBound mixed)) = {.returns [], .diverges} := by
  have hr : ReachedD (updatingReplies emptyReply) (fun i s => atTwoOne i s.globals.length) threeBound mixed := by
    have hp : History (updatingReplies emptyReply) threeBound mixed [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [] mixedFirst := .values .initial ⟨rfl, rfl⟩
    exact ⟨_, _, _, _, hp, rfl, rfl⟩
  ext b
  rw [empty_observation_iff atTwoOne threeBound mixed b]
  simp only [hr, and_true, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem singleton_native_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop)
    (hk : Bound k) (i : Fin k) (hd : D i 0) :
    V1.Execution.InstantiationDiverges (runtimeDHost reply D) (input k) (sourceModule hk [i]) (supplied k) :=
  native_of_reached (model_lookup reply D hk [i]) ⟨i, [], [], _, .initial, Or.inr ⟨rfl, rfl, hd⟩⟩
theorem empty_no_native_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) :
    ¬ V1.Execution.InstantiationDiverges (runtimeDHost reply D) (input k) (sourceModule hk []) (supplied k) := by
  intro h
  obtain ⟨i, remaining, p, s, hp, _⟩ := (model_divergence_iff reply D hk []).mp h
  have hc := updating_history_count reply hp
  simp at hc

theorem empty_native_observations {k : Nat} (D : Fin k → Nat → Prop) (hk : Bound k) :
    V1.Execution.behavioursOf (runtimeDHost emptyReply D) (NoStart.initial (prepared hk [])) = {.returns []} := by
  have hr : ¬ ReachedD (updatingReplies emptyReply) (fun i s => D i s.globals.length) hk [] := by
    rintro ⟨i, remaining, p, s, hp, _⟩
    have hc := updating_history_count emptyReply hp
    simp at hc
  ext b
  rw [empty_observation_iff D hk [] b]
  simp [hr]
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeDivergence.Proofs
