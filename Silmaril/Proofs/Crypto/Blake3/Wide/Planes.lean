module

public import Silmaril.Crypto.Blake3.Wide.Defs
import Mathlib.Tactic

/-! # Planes: `n` values in slots of `w` bits

`planeP w n f = Σ_{i<n} f i * 2^(w i)`. Everything in `Silmaril.Crypto.Blake3.Wide` is a plane:
rows (`w = 64`, `4 k` slots), message and counter planes (`k` slots), spread values (`w = S`) and
the repeated masks of `rep`. This file has the generic facts: bits, bounds, sums, and `rep`.
-/

@[expose] public section

namespace Silmaril.Proofs.Crypto.Blake3.Wide

open Silmaril.Crypto.Blake3.Wide

theorem planeP_zero (w : Nat) (f : Nat → Nat) : planeP w 0 f = 0 := rfl

theorem planeP_succ (w n : Nat) (f : Nat → Nat) :
    planeP w (n + 1) f = planeP w n f + 2 ^ (w * n) * f n := rfl

theorem planeP_congr {w n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    planeP w n f = planeP w n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [planeP_succ, planeP_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem planeP_add (w n : Nat) (f g : Nat → Nat) :
    planeP w n f + planeP w n g = planeP w n (fun i => f i + g i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [planeP_succ, planeP_succ, planeP_succ, ← ih]; ring

theorem planeP_mul (w n c : Nat) (f : Nat → Nat) :
    planeP w n f * c = planeP w n (fun i => f i * c) := by
  induction n with
  | zero => simp [planeP_zero]
  | succ n ih => rw [planeP_succ, planeP_succ, ← ih]; ring

theorem planeP_lt {w n : Nat} {f : Nat → Nat} (h : ∀ i < n, f i < 2 ^ w) :
    planeP w n f < 2 ^ (w * n) := by
  induction n with
  | zero => simp [planeP_zero]
  | succ n ih =>
    rw [planeP_succ]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 : f n + 1 ≤ 2 ^ w := h n (by omega)
    have : 2 ^ (w * (n + 1)) = 2 ^ (w * n) * 2 ^ w := by rw [Nat.mul_succ, Nat.pow_add]
    rw [this]
    calc planeP w n f + 2 ^ (w * n) * f n < 2 ^ (w * n) + 2 ^ (w * n) * f n := by omega
      _ = 2 ^ (w * n) * (f n + 1) := by ring
      _ ≤ 2 ^ (w * n) * 2 ^ w := Nat.mul_le_mul_left _ h2

/-- `planeP` over `m + n` slots: the first `m`, then the rest shifted up. -/
theorem planeP_append (w m n : Nat) (f : Nat → Nat) :
    planeP w (m + n) f = planeP w m f + 2 ^ (w * m) * planeP w n (fun i => f (m + i)) := by
  induction n with
  | zero => simp [planeP_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, planeP_succ, ih, planeP_succ, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc,
      ← Nat.pow_add, ← Nat.mul_add]
    ring

theorem testBit_two_pow_mul_add' {m a b : Nat} (hb : b < 2 ^ m) (i : Nat) :
    (2 ^ m * a + b).testBit i = if i < m then b.testBit i else a.testBit (i - m) := by
  exact Nat.testBit_two_pow_mul_add a hb i

theorem div_of_range {b w n : Nat} (h1 : w * n ≤ b) (h2 : b < w * (n + 1)) :
    b / w = n := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; exact h1
  · rw [Nat.mul_comm]; exact h2

theorem mod_of_range {b w n : Nat} (h1 : w * n ≤ b) (h2 : b < w * (n + 1)) :
    b % w = b - w * n := by
  have := Nat.div_add_mod b w
  rw [div_of_range h1 h2] at this
  omega

/-- The bits of a plane: bit `b` is bit `b % w` of slot `b / w`, if `b / w < n`. -/
theorem testBit_planeP {w n : Nat} {f : Nat → Nat} (hw : 0 < w) (h : ∀ i < n, f i < 2 ^ w)
    (b : Nat) : (planeP w n f).testBit b = (decide (b < w * n) && (f (b / w)).testBit (b % w)) := by
  induction n with
  | zero => simp [planeP_zero]
  | succ n ih =>
    rw [planeP_succ, Nat.add_comm, testBit_two_pow_mul_add' (planeP_lt fun i hi => h i (by omega)),
      ih (fun i hi => h i (by omega))]
    by_cases hb : b < w * n
    · simp [hb, show b < w * (n + 1) by rw [Nat.mul_succ]; omega]
    · simp only [hb, ite_false, decide_false, Bool.false_and]
      by_cases hb2 : b < w * (n + 1)
      · rw [div_of_range (by omega) hb2, mod_of_range (by omega) hb2]; simp [hb2]
      · simp only [hb2, decide_false, Bool.false_and]
        apply Nat.testBit_lt_two_pow
        calc f n < 2 ^ w := h n (by omega)
          _ ≤ 2 ^ (b - w * n) := Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_succ] at hb2; omega)

/-! ## Repeated patterns -/

theorem geom (w n : Nat) : (2 ^ w - 1) * planeP w n (fun _ => 1) = 2 ^ (w * n) - 1 := by
  induction n with
  | zero => simp [planeP_zero]
  | succ n ih =>
    rw [planeP_succ, Nat.mul_add, ih, Nat.mul_one, Nat.mul_succ, Nat.pow_add]
    have h1 : 1 ≤ 2 ^ (w * n) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    rw [Nat.mul_comm (2 ^ w - 1), Nat.mul_sub, Nat.mul_one]
    have : 2 ^ (w * n) ≤ 2 ^ (w * n) * 2 ^ w := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem rep_eq {w : Nat} (hw : 0 < w) (pat n : Nat) : rep pat w n = planeP w n (fun _ => pat) := by
  have hpos : 0 < 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
    omega
  have hdiv : (2 ^ (w * n) - 1) / (2 ^ w - 1) = planeP w n (fun _ => 1) := by
    rw [← geom w n, Nat.mul_div_cancel_left _ hpos]
  simp only [rep, Nat.mul_eq, Nat.sub_eq]
  show pat * ((2 ^ (w * n) - 1) / (2 ^ w - 1)) = _
  rw [hdiv, Nat.mul_comm, planeP_mul]
  exact planeP_congr fun _ _ => Nat.one_mul _

theorem land_two_pow_sub_one (x n : Nat) : Nat.land x (2 ^ n - 1) = x % 2 ^ n := by
  show x &&& (2 ^ n - 1) = _
  exact Nat.and_two_pow_sub_one_eq_mod x n

end Silmaril.Proofs.Crypto.Blake3.Wide
