module

public import Silmaril.Numeric.Exact.Defs
import Silmaril.Proofs.Numeric.Exact.Values

/-! Exact constructors, arithmetic, and partial inverses of the rational value maps. -/

public section

namespace Silmaril.Numeric.Exact

namespace Decimal

@[simp] theorem toRat_ofScaled (m e : Int) :
    (ofScaled m e).toRat = (m : ℚ) * (10 : ℚ) ^ e := rfl

/-- Every member of the subring has a finite signed decimal expansion. -/
theorem exists_ofScaled (x : Decimal) :
    ∃ (m : Int) (n : Nat), x = ofScaled m (-(n : Int)) :=
  Proofs.Numeric.Exact.decimal_exists_ofScaled x

theorem toRat_inj {x y : Decimal} : x.toRat = y.toRat ↔ x = y :=
  ⟨Subtype.ext, congrArg toRat⟩

theorem toReal_inj {x y : Decimal} : x.toReal = y.toReal ↔ x = y := by
  simp [toReal, toRat_inj]

@[simp] theorem toRat_zero : (0 : Decimal).toRat = 0 := rfl
@[simp] theorem toRat_one : (1 : Decimal).toRat = 1 := rfl
@[simp] theorem toRat_intCast (n : Int) : (n : Decimal).toRat = n := rfl
@[simp] theorem toRat_neg (x : Decimal) : (-x).toRat = -x.toRat := rfl
@[simp] theorem toRat_add (x y : Decimal) : (x + y).toRat = x.toRat + y.toRat := rfl
@[simp] theorem toRat_sub (x y : Decimal) : (x - y).toRat = x.toRat - y.toRat := rfl
@[simp] theorem toRat_mul (x y : Decimal) : (x * y).toRat = x.toRat * y.toRat := rfl

@[simp] theorem ofRat?_toRat (x : Decimal) : ofRat? x.toRat = some x :=
  Proofs.Numeric.Exact.decimal_roundTrip x

/-- The test accepts exactly the representable rationals and returns their unique value. -/
theorem ofRat?_eq_some_iff (q : ℚ) (x : Decimal) : ofRat? q = some x ↔ q = x.toRat := by
  refine ⟨?_, fun h => h ▸ ofRat?_toRat x⟩
  unfold ofRat?
  split <;> simp_all [toRat, Subtype.ext_iff]

theorem ofRat?_eq_none_iff (q : ℚ) : ofRat? q = none ↔ ∀ x : Decimal, q ≠ x.toRat := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, ofRat?_eq_some_iff]

theorem one_third_not_representable : ∀ x : Decimal, 1 / 3 ≠ x.toRat :=
  (ofRat?_eq_none_iff _).mp (by decide +kernel)

end Decimal

namespace Dyadic

@[simp] theorem toRat_ofScaled (m e : Int) :
    (ofScaled m e).toRat = (m : ℚ) * (2 : ℚ) ^ e := by
  simp [ofScaled, _root_.Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow]

@[simp] theorem ofRat?_toRat (x : Dyadic) : ofRat? x.toRat = some x :=
  Proofs.Numeric.Exact.dyadic_roundTrip x

theorem ofRat?_eq_some_iff (q : ℚ) (x : Dyadic) : ofRat? q = some x ↔ q = x.toRat := by
  refine ⟨?_, fun h => h ▸ ofRat?_toRat x⟩
  simp only [ofRat?]
  split <;> grind

theorem ofRat?_eq_none_iff (q : ℚ) : ofRat? q = none ↔ ∀ x : Dyadic, q ≠ x.toRat := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, ofRat?_eq_some_iff]

theorem one_tenth_not_representable : ∀ x : Dyadic, 1 / 10 ≠ x.toRat :=
  (ofRat?_eq_none_iff _).mp (by decide +kernel)

@[simp] theorem toRat_toDecimal (x : Dyadic) : (toDecimal x).toRat = x.toRat := rfl

@[simp] theorem toReal_toDecimal (x : Dyadic) : (toDecimal x).toReal = x.toReal := rfl

theorem toDecimal_injective : Function.Injective toDecimal :=
  fun _ _ h => _root_.Dyadic.toRat_inj.mp (congrArg Decimal.toRat h)

@[simp] theorem toDecimal_zero : toDecimal 0 = 0 := rfl
@[simp] theorem toDecimal_one : toDecimal 1 = 1 := by decide +kernel

@[simp] theorem toDecimal_sub (x y : Dyadic) :
    toDecimal (x - y) = toDecimal x - toDecimal y :=
  Decimal.toRat_inj.mp (_root_.Dyadic.toRat_sub x y)

@[simp] theorem toDecimal_add (x y : Dyadic) :
    toDecimal (x + y) = toDecimal x + toDecimal y :=
  Decimal.toRat_inj.mp (_root_.Dyadic.toRat_add x y)

@[simp] theorem toDecimal_mul (x y : Dyadic) :
    toDecimal (x * y) = toDecimal x * toDecimal y :=
  Decimal.toRat_inj.mp (_root_.Dyadic.toRat_mul x y)

@[simp] theorem toDecimal_neg (x : Dyadic) : toDecimal (-x) = -toDecimal x :=
  Decimal.toRat_inj.mp (_root_.Dyadic.toRat_neg x)

/-- Signed coefficients at binary scale `n` acquire a factor of `5 ^ n` at decimal scale `n`. -/
theorem toDecimal_ofScaled_neg (m : Int) (n : Nat) :
    toDecimal (ofScaled m (-(n : Int))) = Decimal.ofScaled (m * 5 ^ n) (-(n : Int)) := by
  apply Decimal.toRat_inj.mp
  simpa only [toRat_toDecimal, toRat_ofScaled, Decimal.toRat_ofScaled] using
    Proofs.Numeric.Exact.scaled_binary_decimal m n

theorem toDecimal_ofScaled_nat (m : Int) (n : Nat) :
    toDecimal (ofScaled m n) = Decimal.ofScaled (m * 2 ^ n) 0 := by
  apply Decimal.toRat_inj.mp
  simp

end Dyadic
end Silmaril.Numeric.Exact
