module
public import Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Defs
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Models
import Silmaril.Proofs.Wasm.V1.SOS.ImportFamilyNativeTraces.Trace
@[expose] public section
namespace Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
open ImportFamily ImportFamilyNativeFinite Silmaril.Wasm.Execution.Runtime V1.Execution

theorem first_history : History (nativeReplies (runtimeHost wordReply)) threeBound mixed
    [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first := .values .initial ⟨rfl, rfl⟩

theorem sample_self_two : Step (nativeDHost wordReply twoSites) (sampleTrace 4) (sampleTrace 5) :=
  (parked_step_iff _ _ _ _ _ _ (runtime_lookup wordReply threeBound mixed _ _ _ _ first_history) _).mpr
    (.inr (.inr ⟨.inr ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩, rfl⟩))

theorem sample_reply_two : Step (nativeDHost wordReply twoSites) (sampleTrace 5) (sampleTrace 6) :=
  (parked_step_iff _ _ _ _ _ _ (runtime_lookup wordReply threeBound mixed _ _ _ _ first_history) _).mpr
    (.inl ⟨second, [.int .i32 201], .inl ⟨rfl, rfl⟩, rfl⟩)

theorem sample_self_one : Step (nativeDHost wordReply twoSites) (sampleTrace 7) (sampleTrace 7) :=
  (parked_step_iff _ _ _ _ _ _ (runtime_lookup wordReply threeBound mixed _ _ _ _ word_middle_history) _).mpr
    (.inr (.inr ⟨.inr ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩, rfl⟩))

/-- Every edge of the explicit original trace is an actual native SOS rule. -/
theorem sample_steps (n : Nat) : Step (nativeDHost wordReply twoSites) (sampleTrace n) (sampleTrace (n + 1)) := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  · exact native_initial_body _ _ _
  · exact body_call_step _ _ _ _ _ _
  · exact (parked_step_iff _ _ _ _ _ _ (prepared_lookup threeBound mixed ⟨0, by decide⟩) _).mpr
      (.inl ⟨first, [.int .i32 0], .inl ⟨rfl, rfl⟩, rfl⟩)
  · exact body_call_step _ _ _ _ _ _
  · exact sample_self_two
  · exact sample_reply_two
  · exact body_call_step _ _ _ _ _ _
  · exact sample_self_one

theorem sample_divergence : Diverges (nativeDHost wordReply twoSites) (NoStart.initial (prepared threeBound mixed)) :=
  ⟨sampleTrace, rfl, sample_steps⟩

theorem sample_before_first (m : Nat) (hm : m < 4) : Lt (rank mixed (sampleTrace (m + 1))) (rank mixed (sampleTrace m)) := by
  have he : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases he with rfl | rfl | rfl | rfl
  · change Lt (10, 0) (11, 0); exact .inl (by decide)
  · change Lt (9, 0) (10, 0); exact .inl (by decide)
  · change Lt (8, 0) (9, 0); exact .inl (by decide)
  · change Lt (7, 0) (8, 0); exact .inl (by decide)

/-- The selected first self-step index really is4, not the eventual-suffix index7. -/
theorem sample_first_iff (n : Nat) :
    (sampleTrace (n + 1) = sampleTrace n ∧ ∀ m < n, Lt (rank mixed (sampleTrace (m + 1))) (rank mixed (sampleTrace m))) ↔ n = 4 := by
  constructor
  · rintro ⟨he, hbefore⟩
    by_contra hn
    have hh : n < 4 ∨ 4 < n := by omega
    rcases hh with hn | hn
    · have hs := sample_before_first n hn
      rw [he] at hs
      simp [Lt] at hs
    · have hs := hbefore 4 hn
      change Lt (7, 0) (7, 0) at hs
      simp [Lt] at hs
  · rintro rfl
    exact ⟨rfl, sample_before_first⟩

theorem sample_constant_suffix (m : Nat) : sampleTrace (7 + m) = sampleTrace 7 := by
  rw [Nat.add_comm]
  rfl

theorem sample_not_constant_from_first : ¬ ∀ m, sampleTrace (4 + m) = sampleTrace 4 := by
  intro h
  have he := congrArg (fun c : V1.Execution.Config (Fin 3) => c.store.globals.length) (h 2)
  change 2 = 1 at he
  omega

theorem sample_exact_sites :
    sampleTrace 4 = parked threeBound ⟨2, by decide⟩ [⟨1, by decide⟩, ⟨0, by decide⟩] [.int .i32 0] first ∧
    sampleTrace 7 = parked threeBound ⟨1, by decide⟩ [⟨0, by decide⟩] rawPrefix second ∧
    (sampleTrace 4).store.globals.map GlobalInst.value = [.int .i32 10] ∧
    (sampleTrace 7).store.globals.map GlobalInst.value = [.int .i32 10, .int .i32 12] := ⟨rfl, rfl, rfl, rfl⟩

theorem parked_identity {k : Nat} {hk : Bound k} {i j : Fin k} {remaining rest : List (Fin k)}
    {p q : Values} {s t : NativeStore k} (he : parked hk i remaining p s = parked hk j rest q t) :
    s = t ∧ p = q ∧ i = j := by
  have hc := congrArg (fun c : V1.Execution.Config (Fin k) => c.code) he
  injection hc with hf
  injection hf with _ _ hb
  injection hb with hl
  injection hl with _ _ hinner
  obtain ⟨hp, ha, _⟩ := values_cons_inj (x := .invoke (address i)) (y := .invoke (address j)) rfl rfl hinner
  have hadd : address i = address j := by injection ha
  have hi : i = j := Fin.ext (congrArg (fun a : FuncAddr => a.value) hadd)
  exact ⟨congrArg (fun c : V1.Execution.Config (Fin k) => c.store) he, hp, hi⟩

/-- Apply original-trace extraction; first selected self-step at4, with its EXACT native store/prefix/token. -/
theorem sample_extraction : ∃ n i remaining p s,
    History (nativeReplies (runtimeHost wordReply)) threeBound mixed (i :: remaining) p s ∧
    sampleTrace n = parked threeBound i remaining p s ∧ nativeDHost wordReply twoSites i s [] .diverged ∧
    sampleTrace (n + 1) = sampleTrace n ∧ n = 4 ∧ s = first ∧ p = [.int .i32 0] ∧ i = ⟨2, by decide⟩ := by
  obtain ⟨n, i, remaining, p, s, hh, he, hD, hself, _, hbefore⟩ := original_first_self_step
    (model_returned_adequate wordReply twoSites threeBound mixed) (runtime_lookup wordReply threeBound mixed) sampleTrace rfl sample_steps
  have hn := (sample_first_iff n).mp ⟨hself, hbefore⟩
  subst n
  have hsite := parked_identity he
  exact ⟨4, i, remaining, p, s, hh, he, hD, hself, rfl, hsite.1.symm, hsite.2.1.symm, hsite.2.2.symm⟩

theorem sample_suffix_index (n : Nat) (hc : ∀ m, sampleTrace (n + m) = sampleTrace n) : 7 ≤ n := by
  by_contra hn
  have h1 := congrArg (fun c : V1.Execution.Config (Fin 3) => (rank mixed c).1) (hc 1)
  have h2 := congrArg (fun c : V1.Execution.Config (Fin 3) => (rank mixed c).1) (hc 2)
  have he : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change 10 = 11 at h1; omega
  · change 9 = 10 at h1; omega
  · change 8 = 9 at h1; omega
  · change 7 = 8 at h1; omega
  · change 6 = 7 at h2; omega
  · change 6 = 7 at h1; omega
  · change 5 = 6 at h1; omega

/-- The generic suffix extraction preserves the exact LATER native token1/store[10,12]/prefix[0,201]. -/
theorem sample_suffix_extraction : ∃ n i remaining p s,
    History (nativeReplies (runtimeHost wordReply)) threeBound mixed (i :: remaining) p s ∧
    sampleTrace n = parked threeBound i remaining p s ∧ nativeDHost wordReply twoSites i s [] .diverged ∧
    (∀ m, sampleTrace (n + m) = sampleTrace n) ∧ 7 ≤ n ∧ s = second ∧ p = rawPrefix ∧ i = ⟨1, by decide⟩ := by
  obtain ⟨n, i, remaining, p, s, hh, he, hD, _, hc⟩ := original_constant_suffix
    (model_returned_adequate wordReply twoSites threeBound mixed) (runtime_lookup wordReply threeBound mixed) sampleTrace rfl sample_steps
  have hn := sample_suffix_index n hc
  have hg : sampleTrace n = sampleTrace 7 := by
    have hidx : n = 7 + (n - 7) := by omega
    rw [hidx]
    exact sample_constant_suffix _
  have hsite := parked_identity (hg.symm.trans he)
  exact ⟨n, i, remaining, p, s, hh, he, hD, hc, hn, hsite.1.symm, hsite.2.1.symm, hsite.2.2.symm⟩
end Silmaril.Wasm.V1.SOS.ImportFamilyNativeTraces.Proofs
