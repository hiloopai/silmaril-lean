module

public import Silmaril.Wasm.Wax.Full.Compile.Validate.Metadata.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Readback.Defs

public section

/-! # What `checkMetadata` gives the decoder's module readback

`decodeModule_outputBytes_code` (decoder) takes its code-metadata premises one by one.
`checkMetadata` (T5) implies these of them:

- distinct function indices;
- distinct hint ordinals per function;
- one-byte frequencies;
- call-target percentages of at most 100.

This module derives them from the checker's definitions. The remaining encoding bounds
are stated in `MetadataJoin.Thms` as `MetadataFits`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.MetadataJoin

open Silmaril.Wasm.Wax.Full.Target Silmaril.Wasm.Wax.Full.Validate

theorem entries_ok {m : Module} : ∀ {es : List (Nat × CodeMetadata)},
    checkEntries m es = .ok () → ∀ e ∈ es,
      ∃ c, m.code[e.1]? = some c ∧ checkCodeMetadata m.funcTypes.length c.body e.2 = .ok ()
  | [], _, _, he => by cases he
  | (k, cm) :: rest, hc, e, he => by
    simp only [checkEntries] at hc
    split at hc
    · rename_i c hcode
      simp only [bind, Except.bind] at hc
      split at hc
      · cases hc
      · rename_i u hu
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨c, hcode, by cases u; exact hu⟩
        · exact entries_ok hc e he
    · cases hc

theorem hintsAt_ok {n : Nat} {instrs : List BInstr} :
    ∀ {hs : List (Nat × Hints Nat)}, checkHintsAt n instrs hs = .ok () →
      ∀ p ∈ hs, ∃ i, checkHint n i p.2 = .ok ()
  | [], _, _, hp => by cases hp
  | (k, h) :: rest, hc, p, hp => by
    simp only [checkHintsAt] at hc
    split at hc
    · rename_i i _
      simp only [bind, Except.bind] at hc
      split at hc
      · cases hc
      · rename_i u hu
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨i, by cases u; exact hu⟩
        · exact hintsAt_ok hc p hp
    · cases hc

theorem checkMetadata_entries {o : Output} (h : checkMetadata o = .ok ()) :
    (o.metadata.code.map (·.1)).Nodup ∧ ∀ e ∈ o.metadata.code,
      ∃ c, o.payload.code[e.1]? = some c ∧
        checkCodeMetadata o.payload.funcTypes.length c.body e.2 = .ok () := by
  simp only [checkMetadata] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hnd
  exact ⟨by simpa using hnd, entries_ok h⟩

/-- What `checkHint` accepts: a one-byte frequency, and call-target percentages of at
most 100. -/
theorem le_sum_of_mem' : ∀ {L : List Nat} {x : Nat}, x ∈ L → x ≤ L.sum
  | y :: L, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have := le_sum_of_mem' hx; simp; omega

theorem checkHint_ok {n : Nat} {i : BInstr} {h : Hints Nat} (hc : checkHint n i h = .ok ()) :
    (∀ v, h.freq = some v → v < 256) ∧ ∀ l, h.targets = some l → ∀ p ∈ l, p.2 ≤ 100 := by
  obtain ⟨br, fr, ts⟩ := h
  refine ⟨fun v hv => ?_, fun l hl p hp => ?_⟩
  · simp only at hv; subst hv
    by_contra hlt
    simp only [checkHint, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at hc
    repeat' split at hc
    all_goals cases hc
  · simp only at hl; subst hl
    have hsum : (l.map (·.2)).sum ≤ 100 := by
      by_contra hlt
      simp only [checkHint, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at hc
      repeat' split at hc
      all_goals cases hc
    have := le_sum_of_mem' (List.mem_map_of_mem (f := (·.2)) hp)
    omega

/-- **The premises `checkMetadata` gives.** -/
theorem checkMetadata_premises {o : Output} (h : checkMetadata o = .ok ()) :
    (o.metadata.code.map (·.1)).Nodup ∧
    (∀ e ∈ o.metadata.code, (e.2.hints.map (·.1)).Nodup) ∧
    ∀ e ∈ o.metadata.code, ∀ x ∈ e.2.hints,
      (∀ v, x.2.freq = some v → v < 256) ∧ ∀ l, x.2.targets = some l → ∀ p ∈ l, p.2 ≤ 100 := by
  obtain ⟨hnd, hent⟩ := checkMetadata_entries h
  refine ⟨hnd, fun e he => ?_, fun e he x hx => ?_⟩
  · obtain ⟨c, -, hc⟩ := hent e he
    unfold checkCodeMetadata at hc
    split at hc
    · assumption
    · cases hc
  · obtain ⟨c, -, hc⟩ := hent e he
    unfold checkCodeMetadata at hc
    split at hc
    · obtain ⟨i, hi⟩ := hintsAt_ok hc x hx
      exact checkHint_ok hi
    · cases hc

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Validate.MetadataJoin
