module

public import Silmaril.Numeric.Unum.TypeIII.Defs
import Silmaril.Proofs.Numeric.Unum.TypeIII.Value

/-! Two's-complement reflection of the direct signed decoding formula. -/

public section

namespace Silmaril.Proofs.Numeric.Unum.TypeIII

open Silmaril.Numeric.Unum.TypeIII Posit

/-- Combine the unsigned scale with the fractional part. In these coordinates
the suffix contributes linearly, even when the exponent is truncated. -/
private def coord (f : Fields) : ℚ :=
  4 * ((f.regime : ℚ) + f.suffix / (2 : ℚ) ^ f.suffixBits)

private theorem coord_eq (f : Fields) :
    coord f = (f.scale false : ℚ) + f.fraction := by
  simp only [coord, Fields.scale, Bool.false_eq_true, ↓reduceIte, Fields.fraction,
    Fields.numerator, Fields.exponent, Fields.fractionBits, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast]
  match f.suffixBits with
  | 0 | 1 => simp [Nat.mod_one]; grind
  | m + 2 =>
    have he : ((f.suffix % 2 ^ m : Nat) : ℚ) + (2 : ℚ) ^ m * (f.suffix / 2 ^ m : Nat) = f.suffix := by
      exact_mod_cast Nat.mod_add_div f.suffix (2 ^ m)
    have hn : (2 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by decide)
    simp only [Nat.add_sub_cancel, show 2 - (m + 2) = 0 by omega, pow_zero, mul_one, pow_add]
    grind

private theorem coord_zero (b : Nat) : coord (Fields.scan true b 0) = 0 := by
  cases b <;> simp [Fields.scan, coord]

/-- Runs starting with opposite bits cancel on complementary payload tails.
An exact power of two needs a separate carry case. -/
private theorem scan_reflect (b u v : Nat) (hu : 0 < u) (hv : 0 < v) (h : u + v = 2 ^ b) :
    coord (Fields.scan false b u) + coord (Fields.scan true b v) = 0 := by
  induction b generalizing u v with
  | zero => omega
  | succ b ih =>
    rw [pow_succ] at h
    rw [Fields.scan.eq_2 false u b, Fields.scan.eq_2 true v b]
    rcases lt_trichotomy u (2 ^ b) with hl | he | hr
    · have hsum := ih u (v - 2 ^ b) hu (by omega) (by omega)
      simp only [hl, show ¬v < 2 ^ b by omega, Bool.false_eq_true, ↓reduceIte,
        coord, Int.cast_sub, Int.cast_add, Int.cast_one] at hsum ⊢
      grind
    · have he' : v = 2 ^ b := by omega
      have hz := coord_zero b
      simp only [he, he', lt_self_iff_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_self,
        coord, Int.cast_add, Int.cast_one, Int.cast_neg, Nat.cast_zero, zero_div] at hz ⊢
      grind
    · have hsum : ((u - 2 ^ b : Nat) : ℚ) + v = (2 : ℚ) ^ b := by
        exact_mod_cast (show u - 2 ^ b + v = 2 ^ b by omega)
      have hn : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by decide)
      simp only [hr.not_gt, show v < 2 ^ b by omega, Bool.false_eq_true, ↓reduceIte,
        coord, Int.cast_neg, Int.cast_one, Int.cast_zero]
      grind

private theorem read_reflect (b u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (h : u + v = 2 ^ (b + 1)) :
    coord (Fields.read b u) + coord (Fields.read b v) = 0 := by
  rw [pow_succ] at h
  unfold Fields.read
  rcases lt_trichotomy u (2 ^ b) with hl | he | hr
  · rw [ite_eq_left hl, ite_eq_right (by omega)]
    exact scan_reflect b u _ hu (by omega) (by omega)
  · simp [he, show v = 2 ^ b by omega, coord_zero]
  · rw [ite_eq_right hr.not_gt, ite_eq_left (by omega), add_comm]
    exact scan_reflect b v _ hv (by omega) (by omega)

private theorem value_reflect (f g : Fields) (h : coord f + coord g = 0) :
    (g.value true).toRat = -(f.value false).toRat := by
  rw [coord_eq, coord_eq] at h
  obtain ⟨fl, fr⟩ := fraction_bounds f
  obtain ⟨gl, gr⟩ := fraction_bounds g
  have ha : -2 < f.scale false + g.scale false := by
    exact_mod_cast (show (-2 : ℚ) < (f.scale false : ℚ) + (g.scale false : ℚ) by grind)
  have hb : f.scale false + g.scale false ≤ 0 := by
    exact_mod_cast (show (f.scale false : ℚ) + (g.scale false : ℚ) ≤ 0 by grind)
  rw [value_eq, value_eq]
  change (-2 + g.fraction) * (2 : ℚ) ^ (-(g.scale false + 1)) =
    -((1 + f.fraction) * (2 : ℚ) ^ f.scale false)
  by_cases eq : f.scale false + g.scale false = 0
  · have he : (f.scale false : ℚ) + (g.scale false : ℚ) = 0 := by exact_mod_cast eq
    rw [show g.fraction = 0 by grind, show f.fraction = 0 by grind,
      show f.scale false = -(g.scale false + 1) + 1 by omega, zpow_add_one₀ (by decide)]
    grind
  · have he : (f.scale false : ℚ) + (g.scale false : ℚ) = -1 := by
      exact_mod_cast (show f.scale false + g.scale false = -1 by omega)
    rw [show -(g.scale false + 1) = f.scale false by omega,
      show -2 + g.fraction = -(1 + f.fraction) by grind, neg_mul]

theorem valueAt_reflect {n i j : Nat} (h : 2 ≤ n) (s : Bool) (hi : 0 < i) (hj : 0 < j)
    (hsum : i + j = 2 ^ (n - 1)) : valueAt n (!s) j = -valueAt n s i := by
  rw [show n - 1 = n - 2 + 1 by omega] at hsum
  have hc := read_reflect (n - 2) i j hi hj hsum
  cases s
  · exact value_reflect _ _ hc
  · rw [add_comm] at hc
    exact neg_eq_iff_eq_neg.mp (value_reflect _ _ hc).symm

end Silmaril.Proofs.Numeric.Unum.TypeIII
