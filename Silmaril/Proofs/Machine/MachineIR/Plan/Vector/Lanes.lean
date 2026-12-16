module

public import Silmaril.Machine.MachineIR.Plan.Vector.Defs

/-! The two executable codecs pack lanes differently. For SSE2 the
shifted bits are disjoint. For SsePacked the digits are in base 2^w. -/

public section
namespace Silmaril.Proofs.Machine.MachineIR.Plan.Vector
open Silmaril.X86.Features

private theorem shifted (w i j : Nat) (v : BitVec w) (fits : w * (i + 1) ≤ 128) :
    Sse2.lane w i (v.setWidth 128 <<< (w * j)) = if j = i then v else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [Nat.mul_succ] at fits
  have bound : w * i + k < 128 := by omega
  simp only [Sse2.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hk, bound, decide_true, Bool.true_and]
  rcases Nat.lt_trichotomy j i with lt | eq | gt
  · have h := Nat.mul_le_mul_left w (show j + 1 ≤ i by omega)
    rw [Nat.mul_succ] at h
    rw [BitVec.getLsbD_of_ge v _ (by omega)]
    simp [show j ≠ i by omega]
  · subst j
    simp [show k < 128 by omega]
  · have h := Nat.mul_le_mul_left w (show i + 1 ≤ j by omega)
    rw [Nat.mul_succ] at h
    simp [show j ≠ i by omega, show w * i + k < w * j by omega]

theorem sse2_lane (w n i : Nat) (g : Nat → BitVec w) (hi : i < n) (fits : w * (i + 1) ≤ 128) :
    Sse2.lane w i (Sse2.ofLanes w n g) = g i := by
  have aux (xs : List Nat) :
      Sse2.lane w i (xs.foldr (fun j acc => acc ||| ((g j).setWidth 128 <<< (w * j))) 0) =
        if i ∈ xs then g i else 0 := by
    induction xs with
    | nil => simp [Sse2.lane]
    | cons j xs ih =>
      have distrib (a b : BitVec 128) : Sse2.lane w i (a ||| b) =
          Sse2.lane w i a ||| Sse2.lane w i b := BitVec.extractLsb'_or
      rw [List.foldr_cons, distrib, shifted _ _ _ _ fits, ih]
      by_cases he : j = i
      · subst j
        by_cases hm : i ∈ xs <;> simp [hm]
      · simp [he, Ne.symm he]
  rw [Sse2.ofLanes, aux, ite_eq_left (List.mem_range.mpr hi)]

private def digits (w n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc + f i % 2 ^ w * 2 ^ (i * w)) 0

private theorem digits_succ (w n : Nat) (f : Nat → Nat) :
    digits w (n + 1) f = f 0 % 2 ^ w + digits w n (fun i => f (i + 1)) * 2 ^ w := by
  have scale (xs : List Nat) :
      xs.foldr (fun i acc => acc + f (i + 1) % 2 ^ w * 2 ^ ((i + 1) * w)) 0 =
        xs.foldr (fun i acc => acc + f (i + 1) % 2 ^ w * 2 ^ (i * w)) 0 * 2 ^ w := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      rw [List.foldr_cons, List.foldr_cons, ih, Nat.succ_mul, Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
  unfold digits
  rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
  simp only [Nat.succ_eq_add_one, scale, Nat.zero_mul, Nat.pow_zero, Nat.mul_one, Nat.add_comm]

private theorem digits_bound (w n : Nat) (f : Nat → Nat) : digits w n f < 2 ^ (n * w) := by
  induction n generalizing f with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits_succ, Nat.succ_mul, Nat.pow_add]
    have h := Nat.mul_le_mul_right (2 ^ w) (ih (fun i => f (i + 1)))
    have hmod := Nat.mod_lt (f 0) (Nat.pow_pos (a := 2) (n := w) (by decide))
    rw [Nat.succ_mul] at h
    omega

private theorem digit (w n i : Nat) (f : Nat → Nat) (hi : i < n) :
    digits w n f / 2 ^ (i * w) % 2 ^ w = f i % 2 ^ w := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [digits_succ]
    cases i with
    | zero => simp
    | succ i =>
      have hp : 0 < 2 ^ w := Nat.pow_pos (by decide)
      rw [Nat.succ_mul, Nat.add_comm (i * w), Nat.pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]
      exact ih i (fun j => f (j + 1)) (by omega)

theorem packed_lane (w i : Nat) (f : Nat → Nat) (hi : i < 128 / w) :
    SsePacked.lane w i (SsePacked.ofLanes w f) = BitVec.ofNat w (f i) := by
  have bound := Nat.lt_of_lt_of_le (digits_bound w (128 / w) f)
    (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self 128 w))
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 128 (digits w (128 / w) f)).extractLsb' (i * w) w).toNat = _
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound,
    Nat.shiftRight_eq_div_pow, digit _ _ _ _ hi, BitVec.toNat_ofNat]

end Silmaril.Proofs.Machine.MachineIR.Plan.Vector
