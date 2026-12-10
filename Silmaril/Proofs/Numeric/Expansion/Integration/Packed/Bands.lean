module

public import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Transforms
import Silmaril.Numeric.Expansion.Thms
import Mathlib.Tactic.Linarith

/-! Tight endpoints from the odd part of the packed significand. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Integration.Packed

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Integration.Packed EFT.Product

variable {x : Binary64} {q : ℚ} {e d : ℤ}

theorem finer (h : Multiple d q) (he : e ≤ d) : Multiple e q := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨m * 2 ^ (d - e).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  congr 2
  omega

private theorem strip_spec (n : ℕ) (k : ℤ) :
    (n : ℚ) * 2 ^ k = (strip n k).1 * (2 : ℚ) ^ (strip n k).2 ∧
      ((strip n k).1 = 0 ∨ (strip n k).1 % 2 = 1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rw [strip]
    split
    · rename_i hn
      obtain ⟨hv, ho⟩ := ih (n / 2) (by omega) (k + 1)
      refine ⟨?_, ho⟩
      rw [← hv, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
      have he : (n : ℚ) = (n / 2 : ℕ) * 2 := by exact_mod_cast (show n = n / 2 * 2 by omega)
      rw [he]
      ring
    · exact ⟨rfl, by dsimp; omega⟩

private theorem reduced (hf : Finite x) :
    val x = Std.signed x.fields.sign ((occupied x).1 * (2 : ℚ) ^ bands.low x) ∧
      ((occupied x).1 = 0 ∨ (occupied x).1 % 2 = 1) := by
  change x.fields.exp ≠ Std.Interchange.binary64.expMax at hf
  unfold val Filter.value Binary.datum Std.Interchange.decode
  rw [ite_eq_right hf]
  simp only [bands, occupied]
  split_ifs
  · obtain ⟨he, ho⟩ := strip_spec x.fields.frac (-1074)
    exact ⟨congrArg (Std.signed x.fields.sign) he, ho⟩
  · obtain ⟨he, ho⟩ := strip_spec (2 ^ 52 + x.fields.frac) ((x.fields.exp : ℤ) - 1 + -1074)
    exact ⟨congrArg (Std.signed x.fields.sign) he, ho⟩

private theorem occupied_spec (hx : val x ≠ 0) :
    ∃ m : ℤ, val x = m * (2 : ℚ) ^ bands.low x ∧ m % 2 = 1 ∧ m.natAbs = (occupied x).1 := by
  obtain ⟨hv, hz | ho⟩ := reduced (finite_of_nonzero hx)
  · simp [hz, Std.signed] at hv
    contradiction
  · cases hsign : x.fields.sign
    · exact ⟨(occupied x).1, by simpa [Std.signed, hsign] using hv, by omega, rfl⟩
    · exact ⟨-((occupied x).1 : ℤ), by simpa [Std.signed, hsign] using hv, by omega, by simp⟩

theorem fits : Fits ops bands := by
  intro x hx
  obtain ⟨m, hv, _, ha⟩ := occupied_spec hx
  have hw : |m| < 2 ^ ((occupied x).1.log2 + 1) := by
    rw [← Int.natCast_natAbs, ha]
    exact_mod_cast Nat.lt_log2_self (n := (occupied x).1)
  have hf := fitsAt_scaled m (bands.low x) _ hw
  rw [← hv] at hf
  exact hf hx

private theorem odd_multiple_iff {m : ℤ} (hv : q = m * (2 : ℚ) ^ d) (ho : m % 2 = 1) :
    Multiple e q ↔ e ≤ d := by
  refine ⟨fun h => ?_, fun he => finer ⟨m, hv⟩ he⟩
  by_contra! he
  obtain ⟨n, hn⟩ := finer h (show d + 1 ≤ e by omega)
  rw [hv, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one] at hn
  have hh : (m : ℚ) = n * 2 := mul_right_cancel₀ (by positivity : (2 : ℚ) ^ d ≠ 0)
    (by rw [hn]; ring)
  have : m = n * 2 := by exact_mod_cast hh
  omega

/-- The lowest occupied bit is the coarsest lattice containing the value. -/
theorem multiple_iff (hx : val x ≠ 0) : Multiple e (val x) ↔ e ≤ bands.low x := by
  obtain ⟨m, hv, ho, _⟩ := occupied_spec hx
  exact odd_multiple_iff hv ho

theorem product_multiple_iff {y : Binary64} (hx : val x ≠ 0) (hy : val y ≠ 0) :
    Multiple e (val x * val y) ↔ e ≤ bands.low x + bands.low y := by
  obtain ⟨m, hm, ho, _⟩ := occupied_spec hx
  obtain ⟨n, hn, hp, _⟩ := occupied_spec hy
  apply odd_multiple_iff (m := m * n)
  · rw [hm, hn, Int.cast_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    ring
  · rw [Int.mul_emod, ho, hp]
    rfl

/-- The exclusive upper endpoint is the smallest strict power-of-two bound. -/
theorem high_le_iff (hx : val x ≠ 0) : bands.high x ≤ e ↔ |val x| < 2 ^ e := by
  have hp : 0 < (2 : ℚ) ^ bands.low x := by positivity
  constructor
  · intro h
    have hb : |val x| + 2 ^ bands.low x ≤ 2 ^ bands.high x := (fits x hx).2.2
    exact (lt_add_of_pos_right _ hp).trans_le
      (hb.trans (zpow_le_zpow_right₀ (by norm_num) h))
  · intro h
    obtain ⟨m, hv, ho, ha⟩ := occupied_spec hx
    have hn : (occupied x).1 ≠ 0 := by omega
    have hl : (2 : ℚ) ^ (occupied x).1.log2 ≤ (occupied x).1 := by
      exact_mod_cast Nat.log2_self_le hn
    have hm : |(m : ℚ)| = (occupied x).1 := by rw [← ha]; simp
    rw [hv, abs_mul, abs_of_pos hp, hm] at h
    by_contra! he
    have hk : e ≤ ((occupied x).1.log2 : ℤ) + bands.low x := by
      change e < bands.low x + ((occupied x).1.log2 + 1 : ℕ) at he
      omega
    have hb := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hk
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast] at hb
    exact (not_lt_of_ge (hb.trans (mul_le_mul_of_nonneg_right hl hp.le))) h

private theorem sign_bit (hx : val x ≠ 0) : x.fields.sign = true ↔ val x < 0 := by
  have hv := (reduced (finite_of_nonzero hx)).1
  have hp : 0 ≤ (occupied x).1 * (2 : ℚ) ^ bands.low x := by positivity
  cases hs : x.fields.sign <;> simp [Std.signed, hs] at hv
  · simp [hv, not_lt.mpr hp]
  · have hn : val x < 0 := lt_of_le_of_ne (by linarith) hx
    simp [hn]

theorem sign_eq {xs : List Binary64} (hn : Normal ops bands xs) :
    sign xs = if value ops xs < 0 then .lt else if 0 < value ops xs then .gt else .eq := by
  cases xs with
  | nil => simp [sign, value]
  | cons x xs =>
    have hm : leading ops (x :: xs) ∈ x :: xs := by
      rw [leading, List.getLastD_cons]
      exact List.getLastD_mem_cons
    obtain ⟨hl, _, hz⟩ := leading_sign fits (by simpa only [ops] using val_zero) hn
    have hs := (sign_bit (hn.1 _ hm)).trans hl.symm
    have he : value ops (x :: xs) ≠ 0 := fun h => List.cons_ne_nil _ _ (hz.mp h)
    rcases lt_or_gt_of_ne he with h | h
    · simp [sign, hs, h]
    · simp [sign, hs, h, not_lt.mpr h.le]

end Silmaril.Proofs.Numeric.Expansion.Integration.Packed
