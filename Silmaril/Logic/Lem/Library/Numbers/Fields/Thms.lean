module

public import Silmaril.Logic.Lem.Library.Numbers.Fields.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Thms
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Fields

/-! # Field operations and unique values on the specified domains -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers

namespace Rational
variable (p : Profile) (z : p.choice Rat)

theorem divide_nonzero (x y : Rat) (h : y ≠ 0) : divide p z x y = x / y := by
  cases p <;> simp only [divide, ite_eq_right h]

theorem divide_iff (x y d : Rat) (h : y ≠ 0) :
    divide p z x y = d ↔ x = d * y := by
  rw [divide_nonzero _ _ _ _ h, div_eq_iff h]

theorem hol_zero (q r : Int → Int) (z x : Rat) : divide (.hol q r) z x 0 = x * z := by
  simp [divide]

theorem isabelle_zero (x : Rat) : divide .isabelle () x 0 = 0 := by
  simp [divide]

/-- The two integer projections satisfy the reconstruction in Num's
rational_test28 for every rational and every choice of reciprocal at zero. -/
theorem reconstruct (x : Rat) :
    divide p z (Rat.ofInt x.num) (Rat.ofInt (.ofNat x.den)) = x := by
  change divide p z (x.num : Rat) (x.den : Rat) = x
  rw [divide_nonzero _ _ _ _ (Nat.cast_ne_zero.mpr x.den_nz), Rat.num_div_den]

/-- Exact condition for the ordinary division formula to agree with
HOL4's rat_cons printer, including the shared inverse of zero. -/
theorem hol_fraction_iff (q r : Int → Int) (z : Rat) (n d : Int) :
    divide (.hol q r) z (Rat.ofInt n) (Rat.ofInt d) = holCons z n d ↔ d ≠ 0 ∨ z = 0 ∨ n = 1 :=
  Proofs.hol_fraction_iff q r z n d

theorem isabelle_fraction (n d : Int) :
    divide .isabelle () (Rat.ofInt n) (Rat.ofInt d) = Rat.divInt n d :=
  (Rat.divInt_eq_div n d).symm

end Rational

namespace Fields

theorem sqrt_iff (p : Profile) (z : p.choice ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    sqrt p z x = y ↔ 0 ≤ y ∧ y ^ 2 = x :=
  Proofs.sqrt_iff p z hx y

/-- At the empty choice value, the implementation agrees with the
actual HOL4 choice expression on all reals. -/
theorem hol_sqrt_choice (q r : Int → Int) (x : ℝ) :
    sqrt (.hol q r) (Classical.epsilon (fun _ : ℝ => False)) x =
      Classical.epsilon (fun u : ℝ => (0 < x → 0 < u) ∧ u ^ 2 = x) :=
  Proofs.hol_sqrt_choice q r x

theorem isabelle_sqrt_neg (x : ℝ) : sqrt .isabelle () (-x) = -sqrt .isabelle () x :=
  Proofs.isabelle_sqrt_neg x

/-- Value of the formula in the ordinary integerSqrt definition. -/
theorem integerSqrt_iff (p : Profile) (z : p.choice ℝ) {i k : Int} (hi : 0 ≤ i) (hk : 0 ≤ k) :
    ⌊sqrt p z (i : ℝ)⌋ = k ↔ k ^ 2 ≤ i ∧ i < (k + 1) ^ 2 :=
  Proofs.integerSqrt_iff p z hi hk

theorem floor_sqrt (p : Profile) (empty : p.choice ℝ) (i : Int) :
    ⌊sqrt p empty (i : ℝ)⌋ = integerRoot p (negativeValue p empty) i :=
  Proofs.floor_sqrt p empty i

/-- The negative inputs that agree form a single interval if k is negative.
For a nonnegative choice there are none. -/
theorem integerRoot_agrees_iff (q r : Int → Int) (k i : Int) :
    integerRoot (.hol q r) k i = integerRoot .isabelle () i ↔
      0 ≤ i ∨ (k < 0 ∧ (k + 1) ^ 2 < -i ∧ -i ≤ k ^ 2) :=
  Proofs.integerRoot_agrees_iff q r k i

end Fields
end Silmaril.Logic.Lem.Library.Numbers
