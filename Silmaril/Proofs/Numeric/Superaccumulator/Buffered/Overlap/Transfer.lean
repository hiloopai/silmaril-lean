module

public import Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Defs
import Silmaril.Numeric.Superaccumulator.Buffered.Thms
import Silmaril.Numeric.Superaccumulator.Overlap.Thms
import Mathlib.Tactic.Ring

/-! # Signed limb placement, word safety and the magnitude of a batch -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap

open Silmaril.Numeric.Superaccumulator.Overlap
open Silmaril.Numeric.Superaccumulator.Buffered Silmaril.Numeric.Superaccumulator.Buffered.Overlap

variable {i f : ℕ} {b : Batch} {s : Block}

set_option exponentiation.threshold 2045 in
theorem batch_bound (hb : b.Rep i f) (he : exponent i ≠ 2047) :
    within (b.grid i) (b.used * maxTerm) := by
  have hm : b.coefficient i ≤ b.used * (2 ^ 53 - 1) := calc
    _ ≤ b.used * (2 ^ 52 - 1 + leading i) := coefficient_le hb
    _ ≤ _ := Nat.mul_le_mul_left _ (by unfold leading; split <;> omega)
  have hs : (2 : ℕ) ^ keyShift i ≤ 2 ^ 2045 :=
    Nat.pow_le_pow_right (by decide) (keyShift_le he).1
  have h := Nat.mul_le_mul hm hs
  rw [Nat.mul_assoc] at h
  have hv : (b.coefficient i : ℤ) * 2 ^ keyShift i ≤ b.used * maxTerm := by
    have hz := Int.ofNat_le.mpr h
    simpa only [maxTerm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hz
  have hz : (0 : ℤ) ≤ (b.coefficient i : ℤ) * 2 ^ keyShift i := by positivity
  unfold within Batch.grid align
  split
  · rw [neg_mul]; omega
  · omega

theorem limbs_exact (hb : b.Rep i f) :
    let t := b.limbs i (keyShift i % 32)
    let sign := signed (negative i)
    radix ^ (keyShift i / 32) * (sign t.lo + radix * (sign t.mid + radix * sign t.hi)) =
      b.grid i := by
  have h := congrArg (fun n : ℕ => (n : ℤ)) (limbs_place hb (keyShift i))
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_mul] at h
  dsimp only
  unfold signed Batch.grid align radix
  split
  · rw [neg_mul, ← h]
    ring
  · rw [← h]
    ring

private theorem deposit_spec (cs : List ℤ) (j : ℕ) (l m h : ℤ) (p : ℕ)
    (hj : j + 2 < cs.length) (hb : bounded cs (room p))
    (hl : within l (radix - 1)) (hm : within m (radix - 1)) (hh : within h (radix - 1)) :
    let ds := deposit3 cs j l m h
    ds.length = cs.length ∧ bounded ds (room (p + 1)) ∧
      value ds = value cs + radix ^ j * (l + radix * (m + radix * h)) := by
  have keep {v} (hv : within v (room p)) : within v (room (p + 1)) := by
    unfold within room at *
    omega
  have grow {v d} (hv : within v (room p)) (hd : within d (radix - 1)) :
      within (v + d) (room (p + 1)) := by
    unfold within room radix at *
    omega
  induction j generalizing cs with
  | zero =>
    match cs with
    | [] | [_] | [_, _] => simp at hj
    | a :: b :: c :: cs =>
      refine ⟨rfl, ?_, ?_⟩
      · intro v hv
        simp only [deposit3, List.mem_cons] at hv
        rcases hv with rfl | rfl | rfl | hv
        · exact grow (hb a (by simp)) hl
        · exact grow (hb b (by simp)) hm
        · exact grow (hb c (by simp)) hh
        · exact keep (hb v (by simp [hv]))
      · simp only [deposit3, value, pow_zero]
        ring
  | succ j ih =>
    cases cs with
    | nil => simp at hj
    | cons a cs =>
      obtain ⟨hn, hd, hv⟩ := ih cs (by simp at hj; omega) (fun v h => hb v (by simp [h]))
      refine ⟨by simp [deposit3, hn], ?_, ?_⟩
      · intro v hm
        rw [deposit3] at hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact keep (hb _ (by simp))
        · exact hd v hm
      · simp only [deposit3, value, hv, pow_succ]
        ring

private theorem prepare_spec (h : Valid s) :
    Valid (prepare s) ∧ (prepare s).pending < budget ∧
      value (prepare s).chunks = value s.chunks := by
  unfold prepare
  split
  · exact ⟨(normalize_spec h).1, by simp [normalize, budget], (normalize_spec h).2.2⟩
  · exact ⟨h, by have := h.pending; omega, rfl⟩

theorem transfer_spec (hs : Valid s) (hb : b.Rep i f) (he : exponent i ≠ 2047)
    (hc : s.count + b.used ≤ capacity) :
    Valid (transfer s i b) ∧ value (transfer s i b).chunks = value s.chunks + b.grid i := by
  obtain ⟨ha, hp, hv⟩ := prepare_spec hs
  have hi : keyShift i / 32 + 2 < (prepare s).chunks.length := by
    rw [ha.length]
    have := (keyShift_le he).1
    unfold width
    omega
  have delta {d : ℕ} (h : d < 2 ^ 32) : within (signed (negative i) d) (radix - 1) := by
    unfold within signed radix
    split <;> omega
  obtain ⟨hl, hm, hh, _⟩ := limbs_spec hb (Nat.mod_lt (keyShift i) (by decide : 0 < 32))
  obtain ⟨hn, hd, hz⟩ := deposit_spec _ _ _ _ _ _ hi ha.digits (delta hl) (delta hm) (delta hh)
  have val : value (transfer s i b).chunks = value s.chunks + b.grid i := by
    simp only [transfer, hz, hv, limbs_exact hb]
  refine ⟨⟨hn.trans ha.length, hc, hp, hd, ?_⟩, val⟩
  rw [val]
  have := batch_bound hb he
  have := hs.magnitude
  simp only [transfer, Nat.cast_add, add_mul, within] at *
  omega

end Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap
