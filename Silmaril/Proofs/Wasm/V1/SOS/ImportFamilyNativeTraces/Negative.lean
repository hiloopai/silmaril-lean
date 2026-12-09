module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Positive
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Divergence
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution Silmaril.Wasm.Execution.Runtime V1.Execution

theorem wrong_no_divergence : ¬ Diverges (nativeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed)) := by
  intro h
  obtain ⟨i, remaining, p, s, hh, hi, hc⟩ := (model_divergence_iff wordReply atOneOne threeBound mixed).mp h
  have hd := model_history_drop wordReply hh
  rw [hc] at hd
  simp [mixed] at hd
  obtain ⟨rfl, _⟩ := hd
  contradiction

theorem wrong_actual_pending : Steps (nativeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed)) (sampleTrace 4) :=
  pending_prefix (model_returned_adequate wordReply atOneOne threeBound mixed) (runtime_lookup wordReply threeBound mixed) first_history

theorem wrong_enabled_same_store : nativeDHost wordReply atOneOne (⟨1, by decide⟩ : Fin 3) first [] .diverged ∧
    ¬ nativeDHost wordReply atOneOne (⟨2, by decide⟩ : Fin 3) first [] .diverged := by
  constructor
  · exact .inr ⟨rfl, rfl, rfl, rfl⟩
  · simp [nativeDHost, runtimeHost, atOneOne]

/-- The wrong token really has a native local D self-step at the SAME actually reached store/prefix. -/
theorem wrong_other_local_step : Step (nativeDHost wordReply atOneOne)
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first)
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first) :=
  (parked_step_iff _ threeBound ⟨1, by decide⟩ _ _ first (prepared_lookup threeBound mixed ⟨1, by decide⟩) _).mpr
    (.inr (.inr ⟨wrong_enabled_same_store.1, rfl⟩))

theorem wrong_other_not_reachable : ¬ Steps (nativeDHost wordReply atOneOne) (NoStart.initial (prepared threeBound mixed))
    (parked threeBound ⟨1, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first) := by
  intro hp
  exact wrong_no_divergence (InfiniteTrace.of_steps hp ⟨(fun _ => _), rfl, (fun _ => wrong_other_local_step)⟩)

theorem final_no_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (hk : Bound k) (schedule : List (Fin k)) :
    ¬ Diverges (nativeDHost reply (finalOnly schedule)) (NoStart.initial (prepared hk schedule)) := by
  intro h
  obtain ⟨i, remaining, p, s, hh, hD⟩ := (model_divergence_iff reply (finalOnly schedule) hk schedule).mp h
  have hc := model_history_count reply hh
  change s.globals.length = schedule.length at hD
  simp only [List.length_cons] at hc
  omega

theorem final_inhabited : Instantiation (nativeDHost emptyReply (finalOnly mixed)) (input 3) (sourceModule threeBound mixed)
    (supplied 3) fourth (moduleInstance 3) (.values []) ∧
    nativeDHost emptyReply (finalOnly mixed) (⟨0, by decide⟩ : Fin 3) fourth [] .diverged := by
  have ho := ((runtime_instantiation_iff emptyReply threeBound mixed).mp success_native_finish).2
  exact ⟨(instantiation_iff (model_returned_adequate emptyReply (finalOnly mixed) threeBound mixed)
    (runtime_lookup emptyReply threeBound mixed)).mpr ⟨rfl, ho⟩, .inr ⟨rfl, rfl, rfl⟩⟩

theorem third_trap_history_bound {remaining : List (Fin 3)} {p : Values} {s : NativeStore 3}
    (hh : History (nativeReplies (runtimeHost thirdTrapReply)) threeBound mixed remaining p s) : s.globals.length ≤ 2 := by
  induction hh with
  | initial => change 0 ≤ 2; omega
  | @values i remaining p q s t prior hr ih =>
    have ht : t = nativeBump i s := (Host.Outcome.returned.inj hr.2).1
    subst t
    by_cases hc : s.globals.length = 2
    · have hd := model_history_drop thirdTrapReply prior
      rw [hc] at hd
      simp [mixed] at hd
      obtain ⟨rfl, _⟩ := hd
      simp [nativeReplies, runtimeHost, thirdTrapReply, hc] at hr
    · simp only [nativeBump, List.length_append, List.length_cons, List.length_nil]
      omega

theorem post_trap_no_divergence : ¬ Diverges (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed)) := by
  intro h
  obtain ⟨i, remaining, p, s, hh, hc⟩ := (model_divergence_iff thirdTrapReply postTrapOnly threeBound mixed).mp h
  have hb := third_trap_history_bound hh
  change s.globals.length = 3 at hc
  omega

theorem post_trap_inhabited : Instantiation (nativeDHost thirdTrapReply postTrapOnly) (input 3) (sourceModule threeBound mixed)
    (supplied 3) third (moduleInstance 3) .trap ∧
    nativeDHost thirdTrapReply postTrapOnly (⟨0, by decide⟩ : Fin 3) third [] .diverged := by
  exact ⟨(instantiation_iff (model_returned_adequate thirdTrapReply postTrapOnly threeBound mixed)
    (runtime_lookup thirdTrapReply threeBound mixed)).mpr ⟨rfl, trap_exact_policy, trivial⟩, .inr ⟨rfl, rfl, rfl⟩⟩

theorem post_trap_raw_reached : Steps (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed))
    (trapped rawPrefix (nativeCalls threeBound [⟨0, by decide⟩]) third) := by
  have hp := pending_prefix (model_returned_adequate thirdTrapReply postTrapOnly threeBound mixed)
    (runtime_lookup thirdTrapReply threeBound mixed) trap_middle_history
  refine hp.tail ?_
  exact (parked_step_iff _ _ _ _ _ _ (runtime_lookup thirdTrapReply threeBound mixed _ _ _ _ trap_middle_history) _).mpr
    (.inr (.inl ⟨third, .inl ⟨rfl, rfl⟩, rfl⟩))

theorem post_trap_partial_prefix : Steps (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed))
    (trapped [.int .i32 0] (nativeCalls threeBound [⟨0, by decide⟩]) third) :=
  post_trap_raw_reached.tail (trap_prefix_step _ _ [.int .i32 0] (.int .i32 201) _)

theorem post_trap_partial_tail : Steps (nativeDHost thirdTrapReply postTrapOnly) (NoStart.initial (prepared threeBound mixed))
    (trapped rawPrefix [] third) := post_trap_raw_reached.tail (trap_tail_step _ _ _ (.source (.call (index threeBound ⟨0, by decide⟩))) [])

theorem empty_no_divergence {k : Nat} (reply : Fin k → Nat → NativeResult) (D : Fin k → Nat → Prop) (hk : Bound k) :
    ¬ Diverges (nativeDHost reply D) (NoStart.initial (prepared hk [])) := by
  intro h
  obtain ⟨i, remaining, p, s, hh, _⟩ := (model_divergence_iff reply D hk []).mp h
  have hc := model_history_count reply hh
  simp at hc

theorem absent_no_divergence {k : Nat} (hk : Bound k) (schedule : List (Fin k)) :
    ¬ Diverges noHostCalls (NoStart.initial (prepared hk schedule)) := by
  intro h
  obtain ⟨i, remaining, p, s, _, hd⟩ := (divergence_iff (actual_adequate noHostCalls hk schedule) (absent_lookup hk schedule)).mp h
  exact hd.elim
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
