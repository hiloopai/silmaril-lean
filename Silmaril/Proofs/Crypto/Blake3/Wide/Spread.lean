module

public import Silmaril.Proofs.Crypto.Blake3.Wide.Lanes
public import Silmaril.Proofs.Crypto.Blake3.Swar.Compress
import Mathlib.Tactic

/-! # Transposition: `spread`, bit reversal and `scatter`

* `spread_eq`: `spread n S v` is the plane of the `2^n` words of `v` at stride `S`.
* `testBit_brev`, `brev_brev`, `brev_succ_lo`, `brev_succ_hi`: bit reversal is an involution on
  `[0, 2^q)`, and its top-bit recursion puts even indices in the low half of the slots.
* `scatter_eq`: `scatter` is the sum of the shifted values.
-/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Wide

open Silmaril.Crypto Silmaril.Crypto.Blake3 Silmaril.Crypto.Blake3.Wide

/-! ## Division with remainder -/

theorem mul_add_div {D r : Nat} (q : Nat) (hr : r < D) : (q * D + r) / D = q := by
  have hD : 0 < D := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hr, Nat.zero_add]

theorem mul_add_mod {D r : Nat} (q : Nat) (hr : r < D) : (q * D + r) % D = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-! ## `spread` -/

/-- After level `e` (block `2^e S`): bit `b` is bit `b % blk` of group `b / blk` of `2^e` words,
for `b % blk < 32 * 2^e` and `b / blk < 2^(n - e)`. -/
def SpreadInv (n S v e x : Nat) : Prop :=
  ∀ b, x.testBit b = (decide (b % (2 ^ e * S) < 32 * 2 ^ e) && decide (b / (2 ^ e * S) < 2 ^ (n - e)) &&
    v.testBit (32 * 2 ^ e * (b / (2 ^ e * S)) + b % (2 ^ e * S)))

theorem testBit_rep_mask {W blk cnt : Nat} (hW0 : 0 < W) (hW : W ≤ blk) (b : Nat) :
    (rep (2 ^ W - 1) blk cnt).testBit b = (decide (b / blk < cnt) && decide (b % blk < W)) := by
  have hblk : 0 < blk := by omega
  rw [rep_eq hblk, testBit_planeP hblk (fun _ _ => by
    have : 2 ^ W ≤ 2 ^ blk := Nat.pow_le_pow_right (by omega) hW
    have : 0 < 2 ^ W := Nat.two_pow_pos W
    omega)]
  simp only [Nat.testBit_two_pow_sub_one]
  congr 1
  rw [Nat.mul_comm]
  exact decide_eq_decide.mpr (Nat.div_lt_iff_lt_mul hblk).symm

theorem spread_step {n S v e x : Nat} (hS : 64 ≤ S) (he : e < n) (hx : SpreadInv n S v (e + 1) x) :
    SpreadInv n S v e (Nat.land (Nat.lor x (Nat.shiftLeft x (Nat.mul (2 ^ e) (Nat.sub S 32))))
      (rep (Nat.sub (2 ^ Nat.mul 32 (2 ^ e)) 1) (Nat.mul (2 ^ e) S) (2 ^ Nat.sub n e))) := by
  intro b
  show ((x ||| x <<< (2 ^ e * (S - 32))) &&& rep (2 ^ (32 * 2 ^ e) - 1) (2 ^ e * S) (2 ^ (n - e))).testBit b = _
  have hp : 0 < 2 ^ e := Nat.two_pow_pos e
  set blk := 2 ^ e * S with hblk
  set W := 32 * 2 ^ e with hW
  have hWblk : 2 * W ≤ blk := by rw [hblk, hW]; nlinarith
  have hsh : 2 ^ e * (S - 32) = blk - W := by rw [hblk, hW, Nat.mul_sub]; ring_nf
  have hB : 2 ^ (e + 1) * S = 2 * blk := by rw [hblk, Nat.pow_succ]; ring
  have hW2 : 32 * 2 ^ (e + 1) = 2 * W := by rw [hW, Nat.pow_succ]; ring
  have hcnt : 2 ^ (n - e) = 2 * 2 ^ (n - (e + 1)) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [Nat.testBit_and, testBit_rep_mask (by omega) (by omega), Nat.testBit_or, Nat.testBit_shiftLeft, hsh]
  simp only [SpreadInv, hB, hW2] at hx
  rw [hx, hx]
  -- write `b = q * blk + r`
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < blk ∧ b = q * blk + r :=
    ⟨b / blk, b % blk, Nat.mod_lt _ (by omega), by rw [Nat.mul_comm]; exact (Nat.div_add_mod b blk).symm⟩
  rw [mul_add_div q hr, mul_add_mod q hr]
  by_cases hrW : r < W
  swap
  · simp [hrW]
  by_cases hq : q < 2 ^ (n - e)
  swap
  · simp [hq]
  simp only [hrW, hq, decide_true, Bool.true_and]
  rcases Nat.even_or_odd' q with ⟨q', rfl | rfl⟩
  · -- even group: the bit stays, the shifted copy is outside the mask
    have e1 : 2 * q' * blk + r = q' * (2 * blk) + r := by ring
    rw [e1, mul_add_div q' (by omega), mul_add_mod q' (by omega)]
    have hq' : q' < 2 ^ (n - (e + 1)) := by omega
    have hsec : (decide (blk - W ≤ q' * (2 * blk) + r) &&
        (decide ((q' * (2 * blk) + r - (blk - W)) % (2 * blk) < 2 * W) &&
          decide ((q' * (2 * blk) + r - (blk - W)) / (2 * blk) < 2 ^ (n - (e + 1))) &&
          v.testBit (2 * W * ((q' * (2 * blk) + r - (blk - W)) / (2 * blk)) +
            (q' * (2 * blk) + r - (blk - W)) % (2 * blk)))) = false := by
      rcases Nat.eq_zero_or_pos q' with h0 | h0
      · subst h0; simp; omega
      · have e2 : q' * (2 * blk) + r - (blk - W) = (q' - 1) * (2 * blk) + (blk + r + W) := by
          have : 1 ≤ q' := h0
          have h3 : q' * (2 * blk) = (q' - 1) * (2 * blk) + 2 * blk := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel this]
          omega
        rw [e2, mul_add_mod _ (by omega)]
        simp; omega
    rw [hsec, Bool.or_false]
    simp [show r < 2 * W by omega, hq', show 2 * W * q' + r = W * (2 * q') + r by ring,
      Nat.mul_comm W]
  · -- odd group: the bit comes from the upper half of the even group below
    have e1 : (2 * q' + 1) * blk + r = q' * (2 * blk) + (blk + r) := by ring
    rw [e1, mul_add_div q' (by omega), mul_add_mod q' (by omega)]
    have hfirst : (decide (blk + r < 2 * W) && decide (q' < 2 ^ (n - (e + 1))) &&
        v.testBit (2 * W * q' + (blk + r))) = false := by simp; omega
    rw [hfirst, Bool.false_or]
    have e2 : q' * (2 * blk) + (blk + r) - (blk - W) = q' * (2 * blk) + (r + W) := by omega
    rw [e2, mul_add_div q' (by omega), mul_add_mod q' (by omega)]
    have hq' : q' < 2 ^ (n - (e + 1)) := by omega
    have h1 : blk - W ≤ q' * (2 * blk) + (blk + r) := by omega
    simp [h1, show r + W < 2 * W by omega, hq',
      show 2 * W * q' + (r + W) = W * (2 * q' + 1) + r by ring, Nat.mul_comm W]

theorem spread_rec {n S v : Nat} (hS : 64 ≤ S) :
    ∀ m, m ≤ n → ∀ x, SpreadInv n S v m x →
      SpreadInv n S v 0 (Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
        (fun e ih x => ih (Nat.land (Nat.lor x (Nat.shiftLeft x (Nat.mul (2 ^ e) (Nat.sub S 32))))
          (rep (Nat.sub (2 ^ Nat.mul 32 (2 ^ e)) 1) (Nat.mul (2 ^ e) S) (2 ^ Nat.sub n e)))) m x) := by
  intro m
  induction m with
  | zero => intro _ x hx; exact hx
  | succ m ih => intro hm x hx; exact ih (by omega) _ (spread_step hS (by omega) hx)

theorem testBit_word (x i j : Nat) :
    (Swar.word x i).testBit j = (decide (j < 32) && x.testBit (32 * i + j)) :=
  Swar.testBit_word x i j

theorem word_lt (x i : Nat) : Swar.word x i < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- `spread` is the plane of the words at stride `S`. -/
theorem spread_eq (n : Nat) {S : Nat} (hS : 64 ≤ S) (v : Nat) :
    spread n S v = planeP S (2 ^ n) (fun i => Swar.word v i) := by
  have init : SpreadInv n S v n (Nat.mod v (2 ^ Nat.mul 32 (2 ^ n))) := by
    intro b
    show (v % 2 ^ (32 * 2 ^ n)).testBit b = _
    rw [Nat.testBit_mod_two_pow, Nat.sub_self, Nat.pow_zero]
    have hp : 0 < 2 ^ n := Nat.two_pow_pos n
    by_cases hb : b < 2 ^ n * S
    · rw [Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb]; simp [Nat.mul_comm]
    · have : ¬ b < 32 * 2 ^ n := by nlinarith
      have h1 : 1 ≤ b / (2 ^ n * S) := (Nat.one_le_div_iff (by positivity)).mpr (by omega)
      simp [this, show ¬ b / (2 ^ n * S) < 1 by omega]
  have fin := spread_rec hS n (le_refl n) _ init
  apply Nat.eq_of_testBit_eq; intro b
  unfold spread
  rw [fin b, testBit_planeP (by omega) (fun i _ => Nat.lt_of_lt_of_le (word_lt v i)
    (Nat.pow_le_pow_right (by decide) (by omega))), testBit_word]
  simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.sub_zero]
  have hS0 : 0 < S := by omega
  by_cases h1 : b % S < 32
  · by_cases h2 : b / S < 2 ^ n
    · have : b < S * 2 ^ n := by
        have := Nat.div_add_mod b S; nlinarith [Nat.mod_lt b hS0]
      simp [h1, h2, this]
    · have : ¬ b < S * 2 ^ n := fun h => h2 ((Nat.div_lt_iff_lt_mul hS0).mpr (by rwa [Nat.mul_comm]))
      simp [h2, this]
  · simp [h1]

/-! ## Bit reversal -/

theorem testBit_brevAux (q : Nat) : ∀ j acc i,
    (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
      (fun _ ih j acc => ih (Nat.shiftRight j 1) (Nat.add (Nat.add acc acc) (Nat.land j 1))) q j acc).testBit i =
      if i < q then j.testBit (q - 1 - i) else acc.testBit (i - q) := by
  induction q with
  | zero => intro j acc i; simp
  | succ q ih =>
    intro j acc i
    rw [ih]
    have e : Nat.add (Nat.add acc acc) (Nat.land j 1) = 2 * acc + j % 2 := by
      show acc + acc + (j &&& 1) = _; rw [Nat.and_one_is_mod]; ring
    rw [e]
    by_cases hi : i < q
    · simp only [hi, ite_true, show i < q + 1 by omega]
      show (j >>> 1).testBit _ = _
      rw [Nat.testBit_shiftRight]; congr 1; omega
    · simp only [hi, ite_false]
      by_cases hiq : i = q
      · subst hiq; simp [Nat.testBit_zero]
      · have : i - q = (i - (q + 1)) + 1 := by omega
        rw [this, Nat.testBit_add_one, show (2 * acc + j % 2) / 2 = acc by omega]
        simp [show ¬ i < q + 1 by omega]

theorem testBit_brev (q j i : Nat) : (brev q j).testBit i = (decide (i < q) && j.testBit (q - 1 - i)) := by
  unfold brev; rw [testBit_brevAux]; split_ifs with h <;> simp [h]

theorem brev_lt (q j : Nat) : brev q j < 2 ^ q :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [testBit_brev]; simp; omega

theorem brev_brev {q j : Nat} (hj : j < 2 ^ q) : brev q (brev q j) = j := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_brev, testBit_brev]
  by_cases hi : i < q
  · simp [hi, show q - 1 - (q - 1 - i) = i by omega, show q - 1 - i < q by omega]
  · simp only [hi, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem brev_succ_lo {q s : Nat} (hs : s < 2 ^ q) : brev (q + 1) s = 2 * brev q s := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_brev]
  rcases i with _ | i
  · simp [Nat.testBit_zero, Nat.testBit_lt_two_pow hs]
  · rw [Nat.testBit_add_one, show 2 * brev q s / 2 = brev q s by omega, testBit_brev]
    simp only [show q + 1 - 1 - (i + 1) = q - 1 - i by omega, show (i + 1 < q + 1) = (i < q) by
      simp]

theorem brev_succ_hi {q s : Nat} (hs : s < 2 ^ q) : brev (q + 1) (s + 2 ^ q) = 2 * brev q s + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_brev]
  have hb : (s + 2 ^ q).testBit q = true := by
    rw [Nat.add_comm, Nat.testBit_two_pow_add_eq]; simp [Nat.testBit_lt_two_pow hs]
  rcases i with _ | i
  · simp [hb]
  · rw [Nat.testBit_add_one, show (2 * brev q s + 1) / 2 = brev q s by omega, testBit_brev]
    simp only [show q + 1 - 1 - (i + 1) = q - 1 - i by omega]
    by_cases hi : i < q
    · simp only [hi, show i + 1 < q + 1 by omega, decide_true, Bool.true_and]
      rw [Nat.add_comm, Nat.testBit_two_pow_add_gt (by omega)]
    · simp [hi, show ¬ i + 1 < q + 1 by omega]

/-! ## `scatter` -/

theorem scatter_aux (q : Nat) (f : Nat → Nat) (vals : List Nat) : ∀ j acc,
    (List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ acc => acc)
      (fun v _ ih j acc => ih (Nat.succ j) (Nat.add acc (Nat.shiftLeft (f v) (Nat.mul 64 (brev q j)))))
      vals j acc) =
      acc + ∑ t ∈ Finset.range vals.length, f vals[t]! * 2 ^ (64 * brev q (j + t)) := by
  induction vals with
  | nil => intro j acc; simp
  | cons v vs ih =>
    intro j acc
    simp only [ih, List.length_cons, Finset.sum_range_succ']
    simp [Nat.shiftLeft_eq, Nat.add_assoc, Nat.add_comm 1, Nat.succ_eq_add_one]
    ring_nf

theorem scatter_eq (q : Nat) (f : Nat → Nat) (vals : List Nat) :
    scatter q f vals = ∑ t ∈ Finset.range vals.length, f vals[t]! * 2 ^ (64 * brev q t) := by
  unfold scatter; rw [scatter_aux]; simp

theorem planeP_eq_sum (w n : Nat) (f : Nat → Nat) :
    planeP w n f = ∑ i ∈ Finset.range n, f i * 2 ^ (w * i) := by
  induction n with
  | zero => simp [planeP_zero]
  | succ n ih => rw [planeP_succ, ih, Finset.sum_range_succ]; ring

/-- Reindexing by bit reversal. -/
theorem sum_brev (q : Nat) (g : Nat → Nat) :
    ∑ t ∈ Finset.range (2 ^ q), g t * 2 ^ (64 * brev q t) =
      planeP 64 (2 ^ q) (fun s => g (brev q s)) := by
  rw [planeP_eq_sum]
  apply Finset.sum_nbij' (brev q) (brev q)
  · intro t _; simp [brev_lt]
  · intro t _; simp [brev_lt]
  · intro t ht; exact brev_brev (Finset.mem_range.mp ht)
  · intro t ht; exact brev_brev (Finset.mem_range.mp ht)
  · intro t ht; rw [brev_brev (Finset.mem_range.mp ht)]

end Silmaril.Proofs.Crypto.Blake3.Wide
