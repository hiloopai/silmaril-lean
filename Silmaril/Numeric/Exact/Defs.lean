module

public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.Dyadic
public import Mathlib.Data.Rat.Lemmas

/-!
# Finite exact values

Both constructors take a signed coefficient and a signed **exponent**. Lean's
dyadic precision is the negative of this exponent. Equality forgets redundant
zeros and scale. Neither type records a zero sign or IEEE exceptional values.
-/

@[expose] public section

namespace Silmaril.Numeric.Exact

-- Re-export Lean's canonical type and its value maps without a competing type name.
export _root_ (Dyadic)

namespace Dyadic
export _root_.Dyadic (toRat toReal)
end Dyadic

/-- Construct the exact value `coefficient * 2 ^ exponent`. -/
def Dyadic.ofScaled (coefficient exponent : Int) : Dyadic :=
  .ofIntWithPrec coefficient (-exponent)

/-- Accept the dyadic candidate only when no rounding occurred. -/
def Dyadic.ofRat? (q : ℚ) : Option Dyadic :=
  let x := q.toDyadic q.den.log2
  if x.toRat = q then some x else none

/-- Rationals whose reduced denominator divides a power of ten. -/
def decimalRing : Subring ℚ where
  carrier := {q | ∃ n : Nat, q.den ∣ 10 ^ n}
  zero_mem' := ⟨0, by decide⟩
  one_mem' := ⟨0, by decide⟩
  neg_mem' := by rintro x ⟨n, hn⟩; exact ⟨n, hn⟩
  add_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [pow_add]; exact (Rat.add_den_dvd x y).trans (mul_dvd_mul hm hn)⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [pow_add]; exact (Rat.mul_den_dvd x y).trans (mul_dvd_mul hm hn)⟩

/-- A finite decimal stored as a reduced rational. Arithmetic is inherited from the subring. -/
abbrev Decimal := ↥decimalRing

def Decimal.toRat (x : Decimal) : ℚ := x.val

def Decimal.toReal (x : Decimal) : ℝ := x.toRat

theorem ten_pow_mem (e : Int) : (10 : ℚ) ^ e ∈ decimalRing := by
  rcases e with n | n
  · exact decimalRing.pow_mem (intCast_mem decimalRing 10) n
  · rw [zpow_negSucc, ← inv_pow]; exact decimalRing.pow_mem ⟨1, by decide +kernel⟩ (n + 1)

/-- Construct the exact value `coefficient * 10 ^ exponent`. -/
def Decimal.ofScaled (coefficient exponent : Int) : Decimal :=
  ⟨(coefficient : ℚ) * (10 : ℚ) ^ exponent,
    decimalRing.mul_mem (intCast_mem _ _) (ten_pow_mem exponent)⟩

/-- Test for a terminating decimal expansion without factoring the denominator. -/
def Decimal.ofRat? (q : ℚ) : Option Decimal :=
  if h : q.den ∣ 10 ^ q.den.log2 then some ⟨q, q.den.log2, h⟩ else none

/-- Embed without constructing a decimal digit string or a power of five. -/
def Dyadic.toDecimal (x : Dyadic) : Decimal :=
  ⟨x.toRat, by
    rcases x with _ | ⟨m, n | n, h⟩
    · exact decimalRing.zero_mem
    · exact ⟨n, pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) n⟩
    · exact intCast_mem _ _⟩

end Silmaril.Numeric.Exact
