module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Reals

/-! # Laws of the real embedding, real division and exact decimals -/

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace Value

theorem real_injective : Function.Injective (real.{u}) := RealProofs.real_injective

/-- Integer conservativity: an integral real is the tagged integer. -/
@[simp] theorem real_intCast (n : ℤ) : real.{u} (n : ℝ) = integer n := RealProofs.real_intCast n

theorem real_eq_integer_iff {r : ℝ} {n : ℤ} : real.{u} r = integer n ↔ r = n :=
  RealProofs.real_eq_integer_iff

theorem asReal_eq_some {x : Value.{u}} {r : ℝ} : x.asReal = some r ↔ real r = x :=
  decode_eq_some real_injective

@[simp] theorem asReal_real (r : ℝ) : (real.{u} r).asReal = some r := asReal_eq_some.mpr rfl

@[simp] theorem asReal_integer (n : ℤ) : (integer.{u} n).asReal = some (n : ℝ) :=
  RealProofs.decode_real_integer n

/-- A real is a tagged integer or carries the real tag, never another kind. -/
theorem real_ne_tagged (r : ℝ) {k : Kind} (hk : k ≠ .integer) (hk' : k ≠ .real) (a : ZFSet.{u}) :
    real.{u} r ≠ tagged k a :=
  RealProofs.real_ne_tagged hk hk' a

theorem real_ne_boolean (r : ℝ) (b : Bool) : real.{u} r ≠ boolean b :=
  RealProofs.real_ne_tagged (by decide) (by decide) _

theorem real_ne_set (r : ℝ) (s : SetData.{u}) : real.{u} r ≠ set s :=
  RealProofs.real_ne_tagged (by decide) (by decide) _

@[simp] theorem asReal_boolean (b : Bool) : (boolean.{u} b).asReal = none :=
  decode_eq_none fun ⟨r, h⟩ => real_ne_boolean r b h

@[simp] theorem asReal_set (s : SetData.{u}) : (set s).asReal = none :=
  decode_eq_none fun ⟨r, h⟩ => real_ne_set r s h

/-- A non-integral real is outside the integer operations' domain. -/
theorem asInt_real_of_not_integral {r : ℝ} (h : ∀ n : ℤ, (n : ℝ) ≠ r) :
    (real.{u} r).asInt = none :=
  RealProofs.asInt_real_of_not_integral h

variable (policy : Unspecified.{u})

theorem div_real (a b : ℝ) (hb : b ≠ 0) : div policy (real a) (real b) = real (a / b) := by
  simp [div, hb]

theorem div_integer (a b : ℤ) (hb : b ≠ 0) :
    div policy (integer a) (integer b) = real ((a : ℝ) / b) := by
  simp [div, hb]

/-- Division of integers is conservative when the quotient is an integer. -/
theorem div_integer_of_dvd (a b : ℤ) (hb : b ≠ 0) (h : b ∣ a) :
    div policy (integer a) (integer b) = integer (a / b) := by
  rw [div_integer policy a b hb, ← real_intCast, Int.cast_div h (by exact_mod_cast hb)]

theorem div_zero (x : Value.{u}) : div policy x (integer 0) = policy .div [x, integer 0] := by
  cases h : x.asReal <;> simp [div, h]

theorem div_bad_left {x y : Value.{u}} (h : x.asReal = none) :
    div policy x y = policy .div [x, y] := by
  simp [div, h]

theorem div_bad_right {x y : Value.{u}} (h : y.asReal = none) :
    div policy x y = policy .div [x, y] := by
  cases hx : x.asReal <;> simp [div, hx, h]

/-! ### Ordered-field operations on reals

Each operation computes in Mathlib's `ℝ` on two real operands, whether they
are integral, non-integral or mixed. -/

@[simp] theorem realAdd_real (a b : ℝ) : realAdd policy (real a) (real b) = real (a + b) := by
  simp [realAdd]

@[simp] theorem realSub_real (a b : ℝ) : realSub policy (real a) (real b) = real (a - b) := by
  simp [realSub]

@[simp] theorem realMul_real (a b : ℝ) : realMul policy (real a) (real b) = real (a * b) := by
  simp [realMul]

@[simp] theorem realNeg_real (a : ℝ) : realNeg policy (real a) = real (-a) := by
  simp [realNeg]

@[simp] theorem realLe_real (a b : ℝ) : realLe policy (real a) (real b) = ofProp (a ≤ b) := by
  simp [realLe]

@[simp] theorem realLt_real (a b : ℝ) : realLt policy (real a) (real b) = ofProp (a < b) :=
  RealProofs.realLt_real policy a b

/-- A mixed sum: the integer operand is the real `n`. -/
theorem realAdd_real_integer (a : ℝ) (n : ℤ) :
    realAdd policy (real a) (integer n) = real (a + n) := by
  rw [← real_intCast, realAdd_real]

theorem realMul_integer_real (n : ℤ) (a : ℝ) :
    realMul policy (integer n) (real a) = real (n * a) := by
  rw [← real_intCast, realMul_real]

/-- A mixed comparison: the integer operand is the real `n`. -/
theorem realLt_integer_real (n : ℤ) (a : ℝ) :
    realLt policy (integer n) (real a) = ofProp ((n : ℝ) < a) := by
  rw [← real_intCast, realLt_real]

theorem realLe_real_integer (a : ℝ) (n : ℤ) :
    realLe policy (real a) (integer n) = ofProp (a ≤ n) := by
  rw [← real_intCast, realLe_real]

/-! ### Integer conservativity

The real operations return the integer operations' results whenever the
operands are not two reals with a non-integral one. This covers two tagged
integers, where both compute the same integer or truth value, and every
operand pair with a non-real member, where both take the same policy branch. -/

theorem realAdd_eq_add {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realAdd policy x y = add policy x y := RealProofs.realAdd_eq_add policy h

theorem realSub_eq_sub {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realSub policy x y = sub policy x y := RealProofs.realSub_eq_sub policy h

theorem realMul_eq_mul {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realMul policy x y = mul policy x y := RealProofs.realMul_eq_mul policy h

theorem realLe_eq_le {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realLe policy x y = le policy x y := RealProofs.realLe_eq_le policy h

theorem realLt_eq_lt {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realLt policy x y = lt policy x y := RealProofs.realLt_eq_lt policy h

theorem realNeg_eq_intNeg {x : Value.{u}} (h : ∀ a, x.asReal = some a → x.asInt.isSome) :
    realNeg policy x = intNeg policy x := RealProofs.realNeg_eq_intNeg policy h

@[simp] theorem realAdd_integer (a b : ℤ) :
    realAdd policy (integer a) (integer b) = integer (a + b) := by
  rw [realAdd_eq_add policy (by simp), add_integer]

@[simp] theorem realSub_integer (a b : ℤ) :
    realSub policy (integer a) (integer b) = integer (a - b) := by
  rw [realSub_eq_sub policy (by simp), sub_integer]

@[simp] theorem realMul_integer (a b : ℤ) :
    realMul policy (integer a) (integer b) = integer (a * b) := by
  rw [realMul_eq_mul policy (by simp), mul_integer]

@[simp] theorem realNeg_integer (a : ℤ) : realNeg policy (integer a) = integer (-a) := by
  rw [realNeg_eq_intNeg policy (by simp), intNeg_integer]

@[simp] theorem realLe_integer (a b : ℤ) :
    realLe policy (integer a) (integer b) = ofProp (a ≤ b) := by
  rw [realLe_eq_le policy (by simp), le_integer]

@[simp] theorem realLt_integer (a b : ℤ) :
    realLt policy (integer a) (integer b) = ofProp (a < b) := by
  rw [← real_intCast, ← real_intCast, realLt_real, Int.cast_lt]

/-! ### Fixed policy on non-real operands -/

theorem realAdd_bad_left {x y : Value.{u}} (h : x.asReal = none) :
    realAdd policy x y = policy .add [x, y] := by
  simp [realAdd, h]

theorem realAdd_bad_right {x y : Value.{u}} (h : y.asReal = none) :
    realAdd policy x y = policy .add [x, y] := by
  cases hx : x.asReal <;> simp [realAdd, hx, h]

theorem realSub_bad_left {x y : Value.{u}} (h : x.asReal = none) :
    realSub policy x y = policy .sub [x, y] := by
  simp [realSub, h]

theorem realMul_bad_right {x y : Value.{u}} (h : y.asReal = none) :
    realMul policy x y = policy .mul [x, y] := by
  cases hx : x.asReal <;> simp [realMul, hx, h]

theorem realNeg_bad {x : Value.{u}} (h : x.asReal = none) :
    realNeg policy x = policy .intNeg [x] := by
  simp [realNeg, h]

/-- The reference `a = b → TRUE` arm of `\leq`, for every value. -/
@[simp] theorem realLe_self (x : Value.{u}) : realLe policy x x = boolean true :=
  RealProofs.realLe_self policy x

theorem realLe_bad_left {x y : Value.{u}} (h : x.asReal = none) (hne : x ≠ y) :
    realLe policy x y = policy .le [x, y] := by
  simp [realLe, h, hne]

/-! ### Integer powers of reals

`realPow` interprets `a ^ b` for a real `a` and an integer `b` when `a ≠ 0`
or `b > 0`. `0 ^ b` with `b ≤ 0` and non-integral exponents keep the integer
power's policy branch. -/

/-- Denotation: Mathlib's integer power of a real base. -/
@[simp] theorem realPow_real_intCast (a : ℝ) (b : ℤ) (h : a ≠ 0 ∨ 0 < b) :
    realPow policy (real a) (integer b) = real (a ^ b) := by
  simp [realPow, h]

/-- Natural exponents: Mathlib's monoid power. -/
@[simp] theorem realPow_real_natCast (a : ℝ) (n : ℕ) (h : a ≠ 0 ∨ n ≠ 0) :
    realPow policy (real a) (integer n) = real (a ^ n) := by
  rw [realPow_real_intCast policy a n (h.imp_right fun h => by omega), zpow_natCast]

/-- Negative exponents: the reciprocal of a natural power of a nonzero base. -/
theorem realPow_real_neg_natCast {a : ℝ} (h : a ≠ 0) (n : ℕ) :
    realPow policy (real a) (integer (-(n : ℤ))) = real (a ^ n)⁻¹ := by
  rw [realPow_real_intCast policy a _ (.inl h), zpow_neg, zpow_natCast]

/-- Zero exponent: `a ^ 0` is the integer `1` for every nonzero real `a`. -/
theorem realPow_real_zero {a : ℝ} (h : a ≠ 0) : realPow policy (real a) (integer 0) = integer 1 := by
  rw [show (integer 0 : Value.{u}) = integer ((0 : ℕ) : ℤ) from rfl,
    realPow_real_natCast policy a 0 (.inl h), pow_zero, ← real_intCast, Int.cast_one]

theorem realPow_real_one (a : ℝ) : realPow policy (real a) (integer 1) = real a := by
  rw [show (integer 1 : Value.{u}) = integer ((1 : ℕ) : ℤ) from rfl,
    realPow_real_natCast policy a 1 (.inr one_ne_zero), pow_one]

/-- Zero base: `0 ^ n = 0` for every positive natural `n`. -/
theorem realPow_zero_natCast {n : ℕ} (h : n ≠ 0) :
    realPow policy (integer 0) (integer n) = integer 0 := by
  rw [← real_intCast 0, Int.cast_zero, realPow_real_natCast policy 0 n (.inr h),
    zero_pow h, ← Int.cast_zero, real_intCast]

/-- `0 ^ 0` is outside the reference domain and keeps the fixed policy. -/
theorem realPow_zero_zero :
    realPow policy (integer 0) (integer 0) = policy .pow [integer 0, integer 0] := by
  simp [realPow]

/-- `0 ^ b` with `b < 0` is outside the reference domain and keeps the fixed policy. -/
theorem realPow_zero_neg {b : ℤ} (h : b < 0) :
    realPow policy (integer 0) (integer b) = policy .pow [integer 0, integer b] := by
  simp [realPow, not_lt.mpr h.le]

/-- A step of the natural-power recursion, through the real product. -/
theorem realPow_succ (a : ℝ) (n : ℕ) (h : a ≠ 0 ∨ n ≠ 0) :
    realPow policy (real a) (integer (n + 1 : ℕ)) =
      realMul policy (realPow policy (real a) (integer n)) (real a) := by
  rw [realPow_real_natCast policy a _ (.inr n.succ_ne_zero), realPow_real_natCast policy a n h,
    realMul_real, pow_succ]

/-- The reciprocal law: for a nonzero base, `a ^ (-b)` is `1 / a ^ b`, through
the real division. -/
theorem realPow_neg (a : ℝ) (h : a ≠ 0) (b : ℤ) :
    realPow policy (real a) (integer (-b)) =
      div policy (integer 1) (realPow policy (real a) (integer b)) := by
  rw [realPow_real_intCast policy a _ (.inl h), realPow_real_intCast policy a _ (.inl h),
    ← real_intCast 1, Int.cast_one, div_real policy _ _ (zpow_ne_zero b h), zpow_neg, one_div]

/-- Integer coherence: unless the base is a non-integral real, or a nonzero
base meets a negative exponent, `realPow` is the integer profile's `pow`,
including its policy calls. -/
theorem realPow_eq_pow {x y : Value.{u}} (h : ∀ a, x.asReal = some a → x.asInt.isSome)
    (hneg : ∀ a (b : ℤ), x.asReal = some a → y = integer b → b < 0 → a = 0) :
    realPow policy x y = pow policy x y := RealProofs.realPow_eq_pow policy h hneg

@[simp] theorem realPow_integer (a b : ℤ) (h : 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0)) :
    realPow policy (integer a) (integer b) = integer (a ^ b.toNat) := by
  rw [realPow_eq_pow policy (by simp) (fun _ c _ hc hlt => by have := integer_injective hc; omega),
    pow_integer policy a b h]

/-- Where the profiles differ: a nonzero integer base with a negative exponent
is the real `a ^ b`, while the integer profile's `pow` calls the policy. -/
theorem realPow_integer_neg {a b : ℤ} (ha : a ≠ 0) (hb : b < 0) :
    realPow policy (integer a) (integer b) = real ((a : ℝ) ^ b) ∧
      pow policy (integer a) (integer b) = policy .pow [integer a, integer b] := by
  refine ⟨?_, pow_unspecified policy a b (by omega)⟩
  rw [← real_intCast a, realPow_real_intCast policy _ _ (.inl (by exact_mod_cast ha))]

theorem realPow_bad_left {x y : Value.{u}} (h : x.asReal = none) :
    realPow policy x y = policy .pow [x, y] := by
  simp [realPow, h]

/-- A non-integer exponent, including a non-integral real, keeps the fixed policy. -/
theorem realPow_bad_right {x y : Value.{u}} (h : y.asInt = none) :
    realPow policy x y = policy .pow [x, y] := by
  cases hx : x.asReal <;> simp [realPow, hx, h]

end Value

theorem SetData.mem_reals {x : Value.{u}} : reals.mem x ↔ ∃ r : ℝ, Value.real r = x := by
  simp only [reals, SetData.mem, ZFSet.mem_range]
  exact ⟨fun ⟨r, h⟩ => ⟨r.down, Value.code_injective h⟩, fun ⟨r, h⟩ => ⟨⟨r⟩, h ▸ rfl⟩⟩

/-- `Int ⊆ Real`, as in §18.4. -/
theorem SetData.integer_mem_reals (n : ℤ) : reals.mem (Value.integer.{u} n) :=
  mem_reals.mpr ⟨n, Value.real_intCast n⟩

/-! ### Intervals with real bounds

Fig. 18.6 defines `a .. b` as `{i ∈ Int : (a ≤ i) ∧ (i ≤ b)}`. On real bounds
this is a set of integers: the integers from `⌈a⌉` to `⌊b⌋`, and no
non-integral real. -/

namespace SetData

/-- The comprehension: the members of `a .. b` are the integers `n` with
`a ≤ n ≤ b` in `ℝ`. -/
theorem mem_realRange {a b : ℝ} {v : Value.{u}} :
    (realRange a b).mem v ↔ ∃ n : ℤ, Value.integer n = v ∧ a ≤ n ∧ (n : ℝ) ≤ b :=
  RealProofs.mem_realRange

@[simp] theorem integer_mem_realRange (a b : ℝ) (n : ℤ) :
    (realRange a b).mem (Value.integer.{u} n) ↔ a ≤ n ∧ (n : ℝ) ≤ b := by
  simp [mem_realRange, Value.integer_injective.eq_iff]

/-- Only integers are members: a non-integral real never is. -/
theorem real_not_mem_realRange {r : ℝ} (hr : ∀ n : ℤ, (n : ℝ) ≠ r) (a b : ℝ) :
    ¬ (realRange a b).mem (Value.real.{u} r) := fun h =>
  let ⟨n, hn, _⟩ := mem_realRange.mp h
  hr n (Value.real_eq_integer_iff.mp hn.symm).symm

/-- Floor and ceiling description: `a .. b` is the integer interval `⌈a⌉ .. ⌊b⌋`. -/
theorem realRange_eq_intRange (a b : ℝ) : realRange.{u} a b = intRange ⌈a⌉ ⌊b⌋ :=
  RealProofs.realRange_eq_intRange a b

/-- Integer bounds give the integer interval. -/
@[simp] theorem realRange_intCast (lo hi : ℤ) : realRange.{u} lo hi = intRange lo hi := by
  rw [realRange_eq_intRange, Int.ceil_intCast, Int.floor_intCast]

/-- The range is empty exactly when no integer lies between the bounds, which
can happen with `a ≤ b`, as in `0.25 .. 0.75`. -/
theorem realRange_eq_empty_iff (a b : ℝ) :
    realRange.{u} a b = empty ↔ ⌊b⌋ < ⌈a⌉ :=
  RealProofs.realRange_eq_empty_iff a b

end SetData

namespace Value

variable (policy : Unspecified.{u})

@[simp] theorem realInterval_real (a b : ℝ) :
    realInterval policy (real a) (real b) = set (SetData.realRange a b) := by
  simp [realInterval]

/-- Mixed bounds: the integer bound is the real `n`. -/
theorem realInterval_real_integer (a : ℝ) (n : ℤ) :
    realInterval policy (real a) (integer n) = set (SetData.intRange ⌈a⌉ n) := by
  rw [← real_intCast n, realInterval_real, SetData.realRange_eq_intRange, Int.floor_intCast]

theorem realInterval_integer_real (n : ℤ) (b : ℝ) :
    realInterval policy (integer n) (real b) = set (SetData.intRange n ⌊b⌋) := by
  rw [← real_intCast n, realInterval_real, SetData.realRange_eq_intRange, Int.ceil_intCast]

/-- Fig. 18.6 read with the profile's own `\leq`: on real bounds `x` and `y`,
the members are the integers `n` with `x \leq n` and `n \leq y`. -/
theorem mem_realInterval_iff_realLe {x y : Value.{u}} {a b : ℝ} (hx : x.asReal = some a)
    (hy : y.asReal = some b) (v : Value.{u}) :
    v.mem (realInterval policy x y) ↔ ∃ n : ℤ, integer n = v ∧
      (realLe policy x (integer n)).isTrue ∧ (realLe policy (integer n) y).isTrue :=
  RealProofs.mem_realInterval_iff_realLe policy hx hy v

/-- Integer coherence: unless both bounds are reals and one is non-integral,
`realInterval` is the integer profile's `interval`, including its policy calls. -/
theorem realInterval_eq_interval {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    realInterval policy x y = interval policy x y := RealProofs.realInterval_eq_interval policy h

@[simp] theorem realInterval_integer (lo hi : ℤ) :
    realInterval policy (integer lo) (integer hi) = set (SetData.intRange lo hi) := by
  rw [realInterval_eq_interval policy (by simp), interval_integer]

/-- Where the profiles differ: with a non-integral real bound the real profile
gives the set of integers between the bounds, while the integer `interval`
calls the policy. -/
theorem realInterval_not_integral_left {r : ℝ} (hr : ∀ n : ℤ, (n : ℝ) ≠ r) (b : ℝ) :
    realInterval policy (real r) (real b) = set (SetData.realRange r b) ∧
      interval policy (real r) (real b) = policy .interval [real r, real b] := by
  simp [interval, asInt_real_of_not_integral hr]

theorem realInterval_not_integral_right (a : ℝ) {r : ℝ} (hr : ∀ n : ℤ, (n : ℝ) ≠ r) :
    realInterval policy (real a) (real r) = set (SetData.realRange a r) ∧
      interval policy (real a) (real r) = policy .interval [real a, real r] := by
  cases h : (real.{u} a).asInt <;> simp [interval, h, asInt_real_of_not_integral hr]

theorem realInterval_bad_left {x y : Value.{u}} (h : x.asReal = none) :
    realInterval policy x y = policy .interval [x, y] := by
  simp [realInterval, h]

theorem realInterval_bad_right {x y : Value.{u}} (h : y.asReal = none) :
    realInterval policy x y = policy .interval [x, y] := by
  cases hx : x.asReal <;> simp [realInterval, hx, h]

end Value

namespace Decimal

/-- Normalization: trailing fractional zeroes do not change a decimal. -/
@[simp] theorem value_append_zero (whole : Nat) (digits : List Char) :
    value whole (digits ++ ['0']) = value whole digits :=
  RealProofs.value_append_zero whole digits

theorem value_zeros (whole k : Nat) : value whole (List.replicate k '0') = whole :=
  RealProofs.value_zeros whole k

theorem denominator_pos (digits : List Char) : 0 < denominator digits :=
  Nat.pow_pos (by decide)

end Decimal

/-- A decimal whose fractional digits are all zero is the tagged integer. -/
theorem Value.decimal_zeros (whole k : Nat) :
    decimal.{u} whole (List.replicate k '0') = integer whole := by
  rw [decimal, Decimal.value_zeros, Rat.cast_natCast, ← Int.cast_natCast, real_intCast]

/-- The decimal is the real quotient of its numerator and denominator numerals. -/
theorem Value.decimal_eq_div (policy : Unspecified.{u}) (whole : Nat) (digits : List Char) :
    decimal whole digits = div policy (integer (Decimal.numerator whole digits))
      (integer (Decimal.denominator digits)) := by
  rw [div_integer policy _ _ (by exact_mod_cast (Decimal.denominator_pos digits).ne')]
  simp [decimal, Decimal.value]

end Silmaril.Logic.Temporal.TLA.Data.Tagged
