module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Reals.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Scalars.Thms

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.RealProofs

universe u

theorem lt_of_mem_realCode {r : ℝ} {q : ℚ}
    (h : natCode.{u} (Encodable.encode q) ∈ realCode.{u} r) : (q : ℝ) < r := by
  obtain ⟨⟨⟨p, hp⟩⟩, hpq⟩ := ZFSet.mem_range.mp h
  have : p = q := Encodable.encode_injective (natCode_injective hpq)
  exact this ▸ hp

theorem mem_realCode {r : ℝ} {q : ℚ} (h : (q : ℝ) < r) :
    natCode.{u} (Encodable.encode q) ∈ realCode.{u} r :=
  ZFSet.mem_range.mpr ⟨⟨⟨q, h⟩⟩, rfl⟩

theorem realCode_injective : Function.Injective (realCode.{u}) := by
  intro r s h
  have below : ∀ {a b : ℝ}, realCode.{u} a = realCode.{u} b → ∀ q : ℚ, (q : ℝ) < a → (q : ℝ) < b :=
    fun hab q hq => lt_of_mem_realCode (hab ▸ mem_realCode hq)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨q, hrq, hqs⟩ := exists_rat_btwn hlt
    exact absurd (below h.symm q hqs) (not_lt.mpr hrq.le)
  · obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hlt
    exact absurd (below h q hqr) (not_lt.mpr hsq.le)

theorem real_of_integral {r : ℝ} (h : (⌊r⌋ : ℝ) = r) : Value.real.{u} r = Value.integer ⌊r⌋ := by
  simp [Value.real, h]

theorem real_of_not_integral {r : ℝ} (h : (⌊r⌋ : ℝ) ≠ r) :
    Value.real.{u} r = Value.tagged .real (realCode r) := by
  simp [Value.real, h]

theorem real_injective : Function.Injective (Value.real.{u}) := by
  intro r s h
  by_cases hr : (⌊r⌋ : ℝ) = r <;> by_cases hs : (⌊s⌋ : ℝ) = s
  · rw [real_of_integral hr, real_of_integral hs] at h
    rw [← hr, ← hs, Value.integer_injective h]
  · rw [real_of_integral hr, real_of_not_integral hs] at h
    exact Kind.noConfusion (Value.tagged_inj.mp h).1
  · rw [real_of_not_integral hr, real_of_integral hs] at h
    exact Kind.noConfusion (Value.tagged_inj.mp h).1
  · rw [real_of_not_integral hr, real_of_not_integral hs] at h
    exact realCode_injective (Value.tagged_inj.mp h).2

theorem real_intCast (n : ℤ) : Value.real.{u} (n : ℝ) = Value.integer n := by
  rw [real_of_integral (by rw [Int.floor_intCast]), Int.floor_intCast]

theorem real_ne_tagged {r : ℝ} {k : Kind} (hk : k ≠ .integer) (hk' : k ≠ .real) (a : ZFSet.{u}) :
    Value.real.{u} r ≠ Value.tagged k a := by
  intro h
  by_cases hr : (⌊r⌋ : ℝ) = r
  · rw [real_of_integral hr] at h
    exact hk (Value.tagged_inj.mp h).1.symm
  · rw [real_of_not_integral hr] at h
    exact hk' (Value.tagged_inj.mp h).1.symm

theorem real_eq_integer_iff {r : ℝ} {n : ℤ} : Value.real.{u} r = Value.integer n ↔ r = n :=
  ⟨fun h => real_injective (h.trans (real_intCast n).symm), fun h => h ▸ real_intCast n⟩

theorem decode_real_integer (n : ℤ) : (Value.integer.{u} n).asReal = some (n : ℝ) :=
  (decode_eq_some real_injective).mpr (real_intCast n)

theorem asInt_real_of_not_integral {r : ℝ} (h : ∀ n : ℤ, (n : ℝ) ≠ r) :
    (Value.real.{u} r).asInt = none :=
  decode_eq_none fun ⟨n, hn⟩ => h n (real_eq_integer_iff.mp hn.symm).symm

theorem digitsValue_append_zero (digits : List Char) :
    Decimal.digitsValue (digits ++ ['0']) = 10 * Decimal.digitsValue digits := by
  simp [Decimal.digitsValue, List.foldl_append]

theorem value_append_zero (whole : Nat) (digits : List Char) :
    Decimal.value whole (digits ++ ['0']) = Decimal.value whole digits := by
  simp only [Decimal.value, Decimal.numerator, Decimal.denominator, digitsValue_append_zero,
    List.length_append, List.length_singleton, pow_succ]
  push_cast
  field_simp

theorem value_zeros (whole k : Nat) : Decimal.value whole (List.replicate k '0') = whole := by
  induction k with
  | zero => simp [Decimal.value, Decimal.numerator, Decimal.denominator, Decimal.digitsValue]
  | succ k ih => rw [List.replicate_succ', value_append_zero, ih]

/-! ## Ordered-field operations -/

theorem asReal_eq_none_of_asInt {x : Value.{u}} (h : x.asReal = none) : x.asInt = none := by
  cases hx : x.asInt with
  | none => rfl
  | some n =>
    rw [← (decode_eq_some Value.integer_injective).mp hx, decode_real_integer] at h
    cases h

/-- Exactly one of: both operands are tagged integers, or some operand is not a
real (and hence not an integer). -/
theorem operands_cases {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    (∃ m n : ℤ, x = Value.integer m ∧ y = Value.integer n) ∨
      (x.asReal = none ∧ x.asInt = none) ∨ (y.asReal = none ∧ y.asInt = none) := by
  cases hx : x.asReal with
  | none => exact .inr (.inl ⟨rfl, asReal_eq_none_of_asInt hx⟩)
  | some a =>
    cases hy : y.asReal with
    | none => exact .inr (.inr ⟨rfl, asReal_eq_none_of_asInt hy⟩)
    | some b =>
      obtain ⟨hxi, hyi⟩ := h a b hx hy
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hxi
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hyi
      exact .inl ⟨m, n, ((decode_eq_some Value.integer_injective).mp hm).symm,
        ((decode_eq_some Value.integer_injective).mp hn).symm⟩

theorem asReal_real (r : ℝ) : (Value.real.{u} r).asReal = some r :=
  (decode_eq_some real_injective).mpr rfl

theorem realLt_real (policy : Unspecified.{u}) (a b : ℝ) :
    Value.realLt policy (Value.real a) (Value.real b) = Value.ofProp (a < b) := by
  simp only [Value.realLt, Value.realLe, asReal_real, Value.isTrue_ofProp, ne_eq,
    real_injective.eq_iff, lt_iff_le_and_ne]

variable (policy : Unspecified.{u})

section
variable {x y : Value.{u}}
  (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome)
include h

theorem realAdd_eq_add : Value.realAdd policy x y = Value.add policy x y := by
  rcases operands_cases h with ⟨m, n, rfl, rfl⟩ | ⟨hx, hx'⟩ | ⟨hy, hy'⟩
  · simp [Value.realAdd, decode_real_integer, ← Int.cast_add, real_intCast]
  · simp [Value.realAdd, Value.add, hx, hx']
  · simp [Value.realAdd, Value.add, hy, hy']

theorem realSub_eq_sub : Value.realSub policy x y = Value.sub policy x y := by
  rcases operands_cases h with ⟨m, n, rfl, rfl⟩ | ⟨hx, hx'⟩ | ⟨hy, hy'⟩
  · simp [Value.realSub, decode_real_integer, ← Int.cast_sub, real_intCast]
  · simp [Value.realSub, Value.sub, hx, hx']
  · simp [Value.realSub, Value.sub, hy, hy']

theorem realMul_eq_mul : Value.realMul policy x y = Value.mul policy x y := by
  rcases operands_cases h with ⟨m, n, rfl, rfl⟩ | ⟨hx, hx'⟩ | ⟨hy, hy'⟩
  · simp [Value.realMul, decode_real_integer, ← Int.cast_mul, real_intCast]
  · simp [Value.realMul, Value.mul, hx, hx']
  · simp [Value.realMul, Value.mul, hy, hy']

theorem realLe_eq_le : Value.realLe policy x y = Value.le policy x y := by
  rcases operands_cases h with ⟨m, n, rfl, rfl⟩ | ⟨hx, hx'⟩ | ⟨hy, hy'⟩
  · simp [Value.realLe, Value.le, decode_real_integer]
  · simp [Value.realLe, Value.le, hx, hx']
  · simp [Value.realLe, Value.le, hy, hy']

theorem realLt_eq_lt : Value.realLt policy x y = Value.lt policy x y := by
  rw [Value.realLt, Value.lt, realLe_eq_le policy h]

end

theorem realNeg_eq_intNeg {x : Value.{u}} (h : ∀ a, x.asReal = some a → x.asInt.isSome) :
    Value.realNeg policy x = Value.intNeg policy x := by
  cases hx : x.asReal with
  | none => simp [Value.realNeg, Value.intNeg, hx, asReal_eq_none_of_asInt hx]
  | some a =>
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (h a hx)
    obtain rfl := ((decode_eq_some Value.integer_injective).mp hn).symm
    simp [Value.realNeg, decode_real_integer, ← Int.cast_neg, real_intCast]

/-- The base is a tagged integer or not a real; the exponent is decoded alike.
A nonzero base never meets a negative exponent. -/
theorem realPow_eq_pow {x y : Value.{u}} (h : ∀ a, x.asReal = some a → x.asInt.isSome)
    (hneg : ∀ a (b : ℤ), x.asReal = some a → y = Value.integer b → b < 0 → a = 0) :
    Value.realPow policy x y = Value.pow policy x y := by
  cases hx : x.asReal with
  | none => simp [Value.realPow, Value.pow, hx, asReal_eq_none_of_asInt hx]
  | some a =>
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (h a hx)
    obtain rfl := ((decode_eq_some Value.integer_injective).mp hm).symm
    cases hy : y.asInt with
    | none => simp [Value.realPow, Value.pow, hy, decode_real_integer]
    | some b =>
      obtain rfl := ((decode_eq_some Value.integer_injective).mp hy).symm
      have ham : (m : ℝ) = a := by simpa [decode_real_integer] using hx
      subst ham
      rcases lt_or_ge b 0 with hb | hb
      · obtain rfl : m = 0 := by exact_mod_cast hneg _ b hx rfl hb
        simp [Value.realPow, Value.pow, hy, decode_real_integer, not_lt.mpr hb.le,
          not_le.mpr hb]
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
        by_cases h0 : m = 0 ∧ n = 0
        · obtain ⟨rfl, rfl⟩ := h0
          simp [Value.realPow, Value.pow, decode_real_integer]
        · have c1 : (m : ℝ) ≠ 0 ∨ 0 < (n : ℤ) := by
            by_cases hm0 : m = 0
            · exact .inr (by omega)
            · exact .inl (by exact_mod_cast hm0)
          have c2 : 0 ≤ (n : ℤ) ∧ (m ≠ 0 ∨ (n : ℤ) ≠ 0) := ⟨hb, by omega⟩
          simp only [Value.realPow, Value.pow, hy, hm, decode_real_integer, c1, c2, ite_true]
          rw [zpow_natCast, ← Int.cast_pow, real_intCast]
          simp

theorem realLe_self (x : Value.{u}) : Value.realLe policy x x = Value.boolean true := by
  classical
  cases h : x.asReal <;> simp [Value.realLe, h, Value.ofProp]

/-! ## Intervals with real bounds -/

theorem mem_realRange {a b : ℝ} {v : Value.{u}} :
    (SetData.realRange a b).mem v ↔ ∃ n : ℤ, Value.integer n = v ∧ a ≤ n ∧ (n : ℝ) ≤ b := by
  rw [SetData.realRange, SetData.mem_sep, SetData.mem_integers]
  exact ⟨And.right, fun h => ⟨let ⟨n, hn, _, _⟩ := h; ⟨n, hn⟩, h⟩⟩

theorem realRange_eq_intRange (a b : ℝ) :
    SetData.realRange.{u} a b = SetData.intRange ⌈a⌉ ⌊b⌋ :=
  SetData.ext fun v => by
    rw [mem_realRange, SetData.mem_intRange]
    simp only [Int.ceil_le, Int.le_floor]

theorem realRange_eq_empty_iff (a b : ℝ) :
    SetData.realRange.{u} a b = SetData.empty ↔ ⌊b⌋ < ⌈a⌉ := by
  have empty : SetData.empty.{u} = SetData.enum [] := rfl
  rw [realRange_eq_intRange, empty]
  constructor
  · intro h
    by_contra hle
    have hmem := (SetData.integer_mem_intRange.{u} ⌈a⌉ ⌊b⌋ ⌈a⌉).mpr ⟨le_rfl, not_lt.mp hle⟩
    rw [h] at hmem
    simp at hmem
  · intro hlt
    refine SetData.ext fun v => ?_
    rw [SetData.mem_intRange]
    simp only [SetData.mem_enum, List.not_mem_nil, iff_false]
    rintro ⟨n, -, h1, h2⟩
    omega

theorem realInterval_eq_interval {x y : Value.{u}}
    (h : ∀ a b, x.asReal = some a → y.asReal = some b → x.asInt.isSome ∧ y.asInt.isSome) :
    Value.realInterval policy x y = Value.interval policy x y := by
  rcases operands_cases h with ⟨m, n, rfl, rfl⟩ | ⟨hx, hx'⟩ | ⟨hy, hy'⟩
  · simp [Value.realInterval, Value.interval, decode_real_integer, realRange_eq_intRange]
  · simp [Value.realInterval, Value.interval, hx, hx']
  · simp [Value.realInterval, Value.interval, hy, hy']

theorem mem_realInterval_iff_realLe {x y : Value.{u}} {a b : ℝ} (hx : x.asReal = some a)
    (hy : y.asReal = some b) (v : Value.{u}) :
    v.mem (Value.realInterval policy x y) ↔ ∃ n : ℤ, Value.integer n = v ∧
      (Value.realLe policy x (Value.integer n)).isTrue ∧
        (Value.realLe policy (Value.integer n) y).isTrue := by
  obtain rfl := (decode_eq_some real_injective).mp hx
  obtain rfl := (decode_eq_some real_injective).mp hy
  simp [Value.realInterval, Value.realLe, asReal_real, decode_real_integer, mem_realRange]

end Silmaril.Logic.Temporal.TLA.Data.Tagged.RealProofs
