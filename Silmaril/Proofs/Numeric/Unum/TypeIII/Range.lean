module

public import Silmaril.Numeric.Unum.TypeIII.Defs
import Silmaril.Proofs.Numeric.Unum.TypeIII.Posit
import Silmaril.Proofs.Numeric.Unum.TypeIII.Value

/-! The first and last nonexceptional payloads delimit the range on each side of zero. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeIII

open Silmaril.Numeric.Unum.TypeIII

private theorem scan_one (b : Nat) :
    Fields.scan false (b + 1) 1 = ⟨-(b + 1 : Int), 0, 0⟩ := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have h : 1 < 2 ^ (b + 1) := by rw [pow_succ]; have := Nat.two_pow_pos b; omega
    rw [Fields.scan.eq_2 false 1 (b + 1), ite_eq_left h, ih]
    simp; omega

theorem read_first (b : Nat) : Fields.read b 1 = ⟨-(b : Int), 0, 0⟩ := by
  cases b with
  | zero => rfl
  | succ b =>
    have h : 1 < 2 ^ (b + 1) := by rw [pow_succ]; have := Nat.two_pow_pos b; omega
    simp [Fields.read, h, scan_one]

private theorem scan_ones (b : Nat) : Fields.scan true b (2 ^ b - 1) = ⟨b, 0, 0⟩ := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have := Nat.two_pow_pos b
    rw [Fields.scan, pow_succ, ite_eq_right (by omega),
      show 2 ^ b * 2 - 1 - 2 ^ b = 2 ^ b - 1 by omega, ih]
    simp

theorem read_last (b : Nat) : Fields.read b (2 ^ (b + 1) - 1) = ⟨b, 0, 0⟩ := by
  have := Nat.two_pow_pos b
  rw [Fields.read, pow_succ, ite_eq_right (by omega),
    show 2 ^ b * 2 - 1 - 2 ^ b = 2 ^ b - 1 by omega, scan_ones]

theorem value_empty (r : Int) (s : Bool) :
    ((Fields.mk r 0 0).value s).toRat =
      if s then -(2 : ℚ) ^ (-(4 * r)) else (2 : ℚ) ^ (4 * r) := by
  rw [value_eq]
  cases s <;> simp [Fields.scale, Fields.exponent, Fields.fraction, Fields.numerator,
    Fields.fractionBits]
  rw [mul_comm, ← zpow_add_one₀ (by decide : (2 : ℚ) ≠ 0)]
  rw [show -1 + -(4 * r) + 1 = -(4 * r) by omega, zpow_neg]

private theorem value_le (s : Bool) (b u v : Nat) (hle : u ≤ v) (hv : v < 2 ^ (b + 1)) :
    ((Fields.read b u).value s).toRat ≤ ((Fields.read b v).value s).toRat := by
  rcases hle.lt_or_eq with h | rfl
  · exact (value_order s b u v h hv).le
  · exact le_rfl

theorem magnitude_bounds {n : Nat} (p : Posit n) (x : Dyadic) (hx : p.decode = some x)
    (h : x ≠ 0) :
    (2 : ℚ) ^ (-(4 * ((n : Int) - 2))) ≤ |x.toRat| ∧ |x.toRat| ≤ (2 : ℚ) ^ (4 * ((n : Int) - 2)) := by
  have hn := p.valid
  have hp := payload_lt p
  rw [show n - 1 = n - 2 + 1 by omega] at hp
  have hu : p.payload ≠ 0 := by
    intro he
    simp only [Posit.decode, he, ↓reduceIte] at hx
    split at hx <;> cases hx
    exact h rfl
  simp only [Posit.decode, hu, ↓reduceIte, Option.some.injEq] at hx
  have lo := value_le p.signBit (n - 2) 1 p.payload (by omega) hp
  have hi := value_le p.signBit (n - 2) p.payload (2 ^ (n - 2 + 1) - 1) (by omega) (by omega)
  unfold Posit.fields at hx
  rw [read_first, value_empty, hx, Int.ofNat_sub hn] at lo
  rw [read_last, value_empty, hx, Int.ofNat_sub hn] at hi
  cases hs : p.signBit <;> simp only [hs, Bool.false_eq_true, ↓reduceIte, mul_neg, neg_neg] at lo hi hx
  · rw [abs_of_pos (hx ▸ value_pos _)]
    exact ⟨lo, hi⟩
  · rw [abs_of_neg (hx ▸ value_neg _)]
    exact ⟨le_neg.mp hi, neg_le.mp lo⟩

end Silmaril.Proofs.Numeric.Unum.TypeIII
