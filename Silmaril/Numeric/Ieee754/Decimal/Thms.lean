module

public import Silmaril.Numeric.Ieee754.Decimal.Defs
public import Mathlib.Analysis.Real.Sqrt
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Conversion
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Error
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Arithmetic
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Integral
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Sqrt
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Quantum
import Silmaril.Numeric.Exact.Thms

/-! # Decimal conversions and arithmetic, with separate numerical and cohort guarantees -/

public section

namespace Silmaril.Numeric.Ieee754.Decimal

variable {F : DecimalFormat}

@[simp] theorem neg_neg (x : Decimal F) : - -x = x := by
  cases x <;> simp [Neg.neg]

@[simp] theorem ofNumber?_isSome (neg : Bool) (n : Number) :
    (ofNumber? (F := F) neg n).isSome ↔ F.Fits n := by
  unfold ofNumber?
  split <;> simp_all

theorem toExact?_finite (neg : Bool) (n : Number) (h : F.Fits n) :
    ((finite neg n h).toExact?).map Exact.Decimal.toRat = some (Std.signed neg n.value) := by
  cases neg <;> simp [toExact?, Exact.Decimal.toRat_ofScaled, Std.signed, Number.value, power]

/-- A supplied, valid cohort member (including either signed zero) survives unchanged. -/
theorem ofNumberWith_fits (mode : RoundingMode) (neg : Bool) (n : Number) (h : F.Fits n) :
    ofNumberWith mode neg n = .pure (.finite neg n h) :=
  Proofs.Numeric.Ieee754.Decimal.ofNumberWith_fits F mode neg n h

theorem roundWith_spec (mode : RoundingMode) (neg : Bool) (x : ℚ) (hx : 0 ≤ x) :
    RoundSpec F mode neg x (roundWith F mode neg x) :=
  Proofs.Numeric.Ieee754.Decimal.roundWith_spec F mode neg x hx

theorem ofNumberWith_spec (mode : RoundingMode) (neg : Bool) (n : Number) :
    RoundSpec F mode neg n.value (ofNumberWith mode neg n) :=
  Proofs.Numeric.Ieee754.Decimal.ofNumberWith_spec F mode neg n

theorem ofRatWith_spec (mode : RoundingMode) (x : ℚ) :
    RoundSpec F mode (decide (x < 0)) |x| (ofRatWith mode x) :=
  Proofs.Numeric.Ieee754.Decimal.ofRatWith_spec F mode x

theorem ofExactWith_spec (mode : RoundingMode) (x : Exact.Decimal) :
    RoundSpec F mode (decide (x.toRat < 0)) |x.toRat| (ofExactWith mode x) :=
  ofRatWith_spec mode x.toRat

/-- Scientific literals supply a preferred quantum and round their exact magnitude once. -/
theorem ofScientific_spec (m : Nat) (s : Bool) (e : Nat) :
    ∃ flags, RoundSpec F .nearestTiesToEven false
      ((m : ℚ) * 10 ^ (if s then -(e : Int) else e))
      ⟨(OfScientific.ofScientific m s e : Decimal F), flags⟩ :=
  ⟨_, ofNumberWith_spec .nearestTiesToEven false ⟨m, if s then -(e : Int) else e⟩⟩

theorem RoundSpec.unique {mode : RoundingMode} {neg : Bool} {x : ℚ} {a b : Result (Decimal F)}
    (ha : RoundSpec F mode neg x a) (hb : RoundSpec F mode neg x b) :
    a.value.datum = b.value.datum ∧ a.flags = b.flags :=
  Proofs.Numeric.Ieee754.Decimal.unique F ha hb

theorem RoundSpec.exact_of_fits {mode : RoundingMode} {neg : Bool} {x : ℚ}
    {out : Result (Decimal F)} (spec : RoundSpec F mode neg x out)
    (n : Number) (hn : F.Fits n) (he : n.value = x) :
    out.value.datum = .fin neg x ∧ out.flags = Flags.empty :=
  Proofs.Numeric.Ieee754.Decimal.exact_of_fits F spec n hn he

@[simp] theorem datum_neg (y : Decimal F) : (-y).datum = y.datum.neg := by
  cases y <;> rfl

/-- Both nearest directions have half-quantum error. Directed errors are strictly
less than one quantum, with the signed direction specified by `ErrorBound`. -/
theorem RoundSpec.error {mode : RoundingMode} {neg : Bool} {x : ℚ} {out : Result (Decimal F)}
    (spec : RoundSpec F mode neg x out) (hx : x ≤ F.maxFinite.value) :
    ∃ r, out.value.datum = .fin neg r ∧ 0 ≤ r ∧ ErrorBound F mode neg x r :=
  Proofs.Numeric.Ieee754.Decimal.error spec hx

/-- Even for zero the supplied operand sign is independent of the exponent sign. -/
theorem ofScientificWith_spec (mode : RoundingMode) (neg : Bool) (m : Nat) (s : Bool) (e : Nat) :
    RoundSpec F mode neg ((m : ℚ) * 10 ^ (if s then -(e : Int) else e))
      (ofScientificWith mode neg m s e) :=
  ofNumberWith_spec mode neg ⟨m, if s then -(e : Int) else e⟩

/-- Agreement with direct rounding of the rational magnitude, up to cohort. -/
theorem ofScientificWith_round (mode : RoundingMode) (neg : Bool) (m : Nat) (s : Bool) (e : Nat) :
    let x := (m : ℚ) * 10 ^ (if s then -(e : Int) else e)
    let a := ofScientificWith (F := F) mode neg m s e
    let b := roundWith F mode neg x
    a.value.datum = b.value.datum ∧ a.flags = b.flags :=
  (ofScientificWith_spec mode neg m s e).unique (roundWith_spec mode neg _ (by positivity))

theorem ofScientificWith_error (mode : RoundingMode) (neg : Bool) (m : Nat) (s : Bool) (e : Nat)
    (hx : (m : ℚ) * 10 ^ (if s then -(e : Int) else e) ≤ F.maxFinite.value) :
    let x := (m : ℚ) * 10 ^ (if s then -(e : Int) else e)
    ∃ r, (ofScientificWith (F := F) mode neg m s e).value.datum = .fin neg r ∧
      0 ≤ r ∧ ErrorBound F mode neg x r :=
  (ofScientificWith_spec mode neg m s e).error hx

/-- No lower normal-range hypothesis is needed. At zero the spacing is `10 ^ F.qmin`. -/
theorem ofScientific_error (m : Nat) (s : Bool) (e : Nat)
    (hx : (m : ℚ) * 10 ^ (if s then -(e : Int) else e) ≤ F.maxFinite.value) :
    let x := (m : ℚ) * 10 ^ (if s then -(e : Int) else e)
    ∃ r, (OfScientific.ofScientific m s e : Decimal F).datum = .fin false r ∧
      0 ≤ r ∧ |r - x| ≤ power (qexp F x) / 2 :=
  ofScientificWith_error .nearestTiesToEven false m s e hx

theorem neg_ofScientific_error (m : Nat) (s : Bool) (e : Nat)
    (hx : (m : ℚ) * 10 ^ (if s then -(e : Int) else e) ≤ F.maxFinite.value) :
    let x := (m : ℚ) * 10 ^ (if s then -(e : Int) else e)
    ∃ r, (-(OfScientific.ofScientific m s e : Decimal F)).datum = .fin true r ∧
      0 ≤ r ∧ |-r - -x| ≤ power (qexp F x) / 2 := by
  obtain ⟨r, hd, hr, he⟩ := ofScientific_error m s e hx
  exact ⟨r, by rw [datum_neg, hd]; rfl, hr, by rwa [neg_sub_neg, abs_sub_comm]⟩

theorem ofScientificWith_zero (mode : RoundingMode) (neg s : Bool) (e : Nat) :
    let out := ofScientificWith (F := F) mode neg 0 s e
    out.value.datum = .fin neg 0 ∧ out.flags = Flags.empty := by
  have spec := ofScientificWith_spec (F := F) mode neg 0 s e
  simp only [Nat.cast_zero, zero_mul] at spec
  exact spec.exact_of_fits ⟨0, 0⟩ (by cases F <;> decide +kernel) (by simp [Number.value])

/-- Success preserves the signed rational. Failure rules out every finite cohort member. -/
theorem ofRat?_spec (x : ℚ) :
    match ofRat? (F := F) x with
    | some y => y.datum = .fin (decide (x < 0)) |x|
    | none => ∀ n, F.Fits n → n.value ≠ |x| :=
  Proofs.Numeric.Ieee754.Decimal.ofRat?_spec F x

theorem ofExact?_spec (x : Exact.Decimal) :
    match ofExact? (F := F) x with
    | some y => y.datum = .fin (decide (x.toRat < 0)) |x.toRat|
    | none => ∀ n, F.Fits n → n.value ≠ |x.toRat| :=
  ofRat?_spec x.toRat

/-! ## Decimal arithmetic -/

theorem negate_spec (x : Decimal F) :
    (negate x).value.datum = x.datum.neg ∧ (negate x).flags = Flags.empty :=
  ⟨datum_neg x, rfl⟩

/-- Numerical rounding, cohort optimality and special-value delivery for the chosen policy. -/
theorem deliver_spec (mode : RoundingMode) (p : NaNPolicy) (xs : List (Decimal F))
    (q : Int) (e : Std.Exact ℚ) : Deliver mode p xs q e (deliver mode p xs q e) :=
  Proofs.Numeric.Ieee754.Decimal.deliver_spec mode p xs q e

theorem addWith_spec (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) :
    Deliver mode p.nan [x, y] (min x.exponent y.exponent)
      (Std.exactAdd mode x.datum y.datum) (addWith mode x y p) :=
  deliver_spec _ _ _ _ _

theorem subWith_spec (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) :
    Deliver mode p.nan [x, y] (min x.exponent y.exponent)
      (Std.exactSub mode x.datum y.datum) (subWith mode x y p) :=
  deliver_spec _ _ _ _ _

theorem mulWith_spec (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) :
    Deliver mode p.nan [x, y] (x.exponent + y.exponent)
      (Std.exactMul x.datum y.datum) (mulWith mode x y p) :=
  deliver_spec _ _ _ _ _

theorem divWith_spec (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) :
    Deliver mode p.nan [x, y] (divExponent x y)
      (Std.exactDiv x.datum y.datum) (divWith mode x y p) :=
  deliver_spec _ _ _ _ _

theorem fmaWith_spec (mode : RoundingMode) (x y z : Decimal F) (p : Policy := {}) :
    Deliver mode p.nan [x, y, z] (min (x.exponent + y.exponent) z.exponent)
      (Std.exactFma p.infZeroQNaN mode x.datum y.datum z.datum) (fmaWith mode x y z p) :=
  deliver_spec _ _ _ _ _

@[simp] theorem addWith_rne (x y : Decimal F) : (addWith .nearestTiesToEven x y).value = x + y := rfl
@[simp] theorem subWith_rne (x y : Decimal F) : (subWith .nearestTiesToEven x y).value = x - y := rfl
@[simp] theorem mulWith_rne (x y : Decimal F) : (mulWith .nearestTiesToEven x y).value = x * y := rfl
@[simp] theorem divWith_rne (x y : Decimal F) : (divWith .nearestTiesToEven x y).value = x / y := rfl
@[simp] theorem fmaWith_rne (x y z : Decimal F) :
    (fmaWith .nearestTiesToEven x y z).value = fma x y z := rfl

/-- No rounding of the residual is needed, even for a quotient larger than the format. -/
theorem remainderWith_spec (x y : Decimal F) (p : Policy := {}) :
    ExactDelivery p.nan [x, y] (remExponent x y) false (Std.exactRem x.datum y.datum)
      (remainderWith x y p) :=
  Proofs.Numeric.Ieee754.Decimal.remainder_spec x y p

/-- The integral magnitude always fits at the requested exponent. -/
theorem roundToIntegralWith_spec (mode : RoundingMode) (signal : Bool) (x : Decimal F)
    (p : Policy := {}) :
    let (e, changed) := Std.exactRoundToIntegral mode x.datum
    ExactDelivery p.nan [x] (max x.exponent 0) (signal && changed) e
      (roundToIntegralWith mode signal x p) :=
  Proofs.Numeric.Ieee754.Decimal.integral_spec mode signal x p

/-- Positive inputs have normal, fitting neighbors. Exactness is decided by squaring. -/
theorem sqrtWith_spec (mode : RoundingMode) (x : Decimal F) (p : Policy := {}) :
    SqrtSpec mode p.nan x (sqrtWith mode x p) :=
  Proofs.Numeric.Ieee754.Decimal.sqrt_spec mode x p

/-- Squared comparisons give the true neighbors of the real root and the ordinary
direction and distance selector, including ties at the lower neighbor's quantum. -/
theorem SqrtBracket.real {x : ℚ} {d u : Number} (h : SqrtBracket F x d u) (mode : RoundingMode) :
    let y := Real.sqrt (x : ℝ)
    (d.value : ℝ) ≤ y ∧ y ≤ (u.value : ℝ) ∧
    (∀ m, F.Admits m → (m.value : ℝ) ≤ y → m.value ≤ d.value) ∧
    (∀ m, F.Admits m → y ≤ (m.value : ℝ) → u.value ≤ m.value) ∧
    ((sqrtChoose mode x d u).value : ℝ) =
      Std.pick mode false (d.coefficient % 2 = 0) y (d.value : ℝ) (u.value : ℝ) :=
  Proofs.Numeric.Ieee754.Decimal.sqrt_real h mode

@[simp] theorem sameQuantum_self (x : Decimal F) : sameQuantum x x := by
  cases x <;> simp [sameQuantum]

theorem sameQuantum_comm (x y : Decimal F) : sameQuantum x y = sameQuantum y x := by
  cases x <;> cases y <;> simp [sameQuantum, eq_comm]

theorem quantizeWith_spec (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) :
    QuantizeSpec mode p.nan x y (quantizeWith mode x y p) :=
  Proofs.Numeric.Ieee754.Decimal.quantize_spec mode x y p

theorem quantizeWith_same (mode : RoundingMode) (b a : Bool) (n m : Number)
    (hn : F.Fits n) (hm : F.Fits m) (eq : n.exponent = m.exponent) (p : Policy := {}) :
    quantizeWith mode (.finite b n hn) (.finite a m hm) p = .pure (.finite b n hn) :=
  Proofs.Numeric.Ieee754.Decimal.quantize_same mode b a n m hn hm eq p

/-- Even an inexact subnormal quantization does not signal underflow. -/
theorem quantizeWith_flags (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) :
    let f := (quantizeWith mode x y p).flags
    f.overflow = false ∧ f.underflow = false ∧ f.divisionByZero = false :=
  Proofs.Numeric.Ieee754.Decimal.quantize_flags mode x y p

theorem scaleBWith_spec (mode : RoundingMode) (x : Decimal F) (k : Int) (p : Policy := {}) :
    Deliver mode p.nan [x] (x.exponent + k) (exactScaleB x k) (scaleBWith mode x k p) :=
  deliver_spec _ _ _ _ _

theorem scaleBWith_fits (mode : RoundingMode) (b : Bool) (n : Number) (hn : F.Fits n)
    (k : Int) (hk : F.Fits ⟨n.coefficient, n.exponent + k⟩) (p : Policy := {}) :
    scaleBWith mode (.finite b n hn) k p = .pure (.finite b ⟨n.coefficient, n.exponent + k⟩ hk) :=
  Proofs.Numeric.Ieee754.Decimal.scaleB_fits mode b n hn k hk p

end Silmaril.Numeric.Ieee754.Decimal
