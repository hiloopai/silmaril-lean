module

public import Silmaril.Numeric.Approx.Integer.Formats.Defs
public import Silmaril.Numeric.Approx.Integer.Thms
public import Silmaril.Numeric.Approx.Formats.Thms

public section

namespace Silmaril.Proofs.Numeric.Approx.Integer

open Silmaril.Numeric Silmaril.Numeric.Approx Silmaril.Numeric.Approx.Formats

variable {α : Type*} [GeneralView α] [HasFormat α] [LawfulFormat α]

theorem exactInt_iff_contains (z : ℤ) : ExactInt α z ↔ (format α).Contains z := by
  simpa [ExactInt] using rational_image α (z : ℚ)

variable {f : Floating}

theorem floating_exactInt_iff (hf : format α = .floating f)
    (hl : f.qmin ≤ 0) (hu : 0 ≤ f.qmax) (z : ℤ) :
    ExactInt α z ↔ ∃ k e : ℕ, k < f.limit ∧ (e : ℤ) ≤ f.qmax ∧
      z.natAbs = k * f.radix ^ e := by
  rw [exactInt_iff_contains, hf]
  change f.Contains z ↔ _
  unfold Floating.Contains
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  constructor
  · rintro ⟨k, e, hk, _, he, hv⟩
    by_cases hn : e < 0
    · have hrad : (1 : ℚ) ≤ f.radix := by
        exact_mod_cast (show 1 ≤ f.radix from le_trans (by decide) f.radix_ge)
      have hsmall : (z.natAbs : ℚ) ≤ k := by
        rw [hv]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (zpow_le_one_of_nonpos₀ hrad hn.le)
      exact ⟨_, 0, lt_of_le_of_lt (Nat.cast_le.mp hsmall) hk, hu, by simp⟩
    · lift e to ℕ using le_of_not_gt hn
      simp only [Floating.quantum, zpow_natCast] at hv
      exact ⟨k, e, hk, he, by exact_mod_cast hv⟩
  · rintro ⟨k, e, hk, he, hv⟩
    exact ⟨k, e, hk, hl.trans (by omega), he, by simp [hv, Floating.quantum]⟩

variable (hf : format α = .floating f) (hl : f.qmin ≤ 0) (hu : 1 ≤ f.qmax)

include hf hl hu in
theorem floating_small {z : ℤ} (h : z.natAbs ≤ f.limit) : ExactInt α z := by
  apply (floating_exactInt_iff hf hl (by omega) z).mpr
  rcases h.lt_or_eq with h | h
  · exact ⟨z.natAbs, 0, h, by omega, by simp⟩
  · have hp := f.precision_pos
    have hb := f.radix_ge
    refine ⟨f.radix ^ (f.precision - 1), 1, ?_, hu, ?_⟩
    · exact Nat.pow_lt_pow_right (by omega) (by omega)
    · rw [h, Floating.limit, ← pow_add, Nat.sub_add_cancel hp]

include hf hl hu in
private theorem large_dvd {z : ℤ} (hz : ExactInt α z) (h : f.limit ≤ z.natAbs) :
    f.radix ∣ z.natAbs := by
  obtain ⟨k, e, hk, _, hv⟩ := (floating_exactInt_iff hf hl (by omega) z).mp hz
  cases e with
  | zero => simp at hv; omega
  | succ e => simp [hv, pow_succ, ← mul_assoc]

include hf hl hu in
private theorem no_adjacent {z w : ℤ} (hz : ExactInt α z) (h : f.limit ≤ z.natAbs)
    (hw : w.natAbs = z.natAbs + 1) : ¬ ExactInt α w := by
  intro he
  have hd := large_dvd hf hl hu hz h
  have hd' := large_dvd hf hl hu he (by omega)
  have : f.radix ∣ 1 := by simpa [hw] using Nat.dvd_sub hd' hd
  have := Nat.le_of_dvd (by decide : 0 < 1) this
  have := f.radix_ge
  omega

include hf hl hu in
theorem floating_exactIntRange : ExactIntRange α f.limit f.limit := by
  have gap {w : ℤ} (hw : w.natAbs = f.limit + 1) : ¬ ExactInt α w :=
    no_adjacent hf hl hu (floating_small hf hl hu (z := f.limit) le_rfl) le_rfl hw
  constructor <;> apply (intRun_finite _).mpr
  · exact ⟨fun k hk => floating_small hf hl hu (by simpa using hk), gap (by omega)⟩
  · exact ⟨fun k hk => floating_small hf hl hu hk, gap rfl⟩

include hf hl hu in
theorem floating_neighborExact_iff (z : ℤ) : NeighborExact α z ↔ z.natAbs < f.limit := by
  constructor
  · rintro ⟨hz, hm, hp⟩
    by_contra! h
    by_cases hs : 0 ≤ z
    · exact no_adjacent hf hl hu hz h (by omega) hp
    · exact no_adjacent hf hl hu hz h (by omega) hm
  · intro h
    exact ⟨floating_small hf hl hu (by omega), floating_small hf hl hu (by omega),
      floating_small hf hl hu (by omega)⟩

end Silmaril.Proofs.Numeric.Approx.Integer
