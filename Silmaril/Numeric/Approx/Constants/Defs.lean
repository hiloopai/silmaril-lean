module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Silmaril.Numeric.Approx.Ball.Defs
public import Silmaril.Numeric.Approx.Formats.Defs
public import Silmaril.Numeric.Ieee754.Precision.Defs

/-! # Real constants and executable rational rounding certificates -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Constants

open Ieee754 Ieee754.Std

inductive Constant where
  | e | pi | tau | halfPi | sqrt2
  deriving DecidableEq, Repr

noncomputable def Constant.real : Constant → ℝ
  | .e => Real.exp 1
  | .pi => Real.pi
  | .tau => 2 * Real.pi
  | .halfPi => Real.pi / 2
  | .sqrt2 => Real.sqrt 2

noncomputable instance : RealView Constant := ⟨Constant.real⟩

/-- Open endpoints allow a tie at an endpoint without a tie at the target. -/
structure Interval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

def Interval.Contains (i : Interval) (x : ℝ) : Prop := (i.lo : ℝ) < x ∧ x < (i.hi : ℝ)

def Interval.midpoint (i : Interval) : ℚ := (i.lo + i.hi) / 2

/-- Computable bound for the error of *any* represented rational. -/
def Interval.error (i : Interval) (r : ℚ) : ℚ := max |r - i.lo| |r - i.hi|

def Interval.decimalUnit (n : ℕ) : Interval := ⟨n / 10 ^ 38, (n + 1) / 10 ^ 38⟩

def piBounds : Interval := .decimalUnit 314159265358979323846264338327950288419

def Constant.bounds : Constant → Interval
  | .e => .decimalUnit 271828182845904523536028747135266249775
  | .pi => piBounds
  | .tau => ⟨2 * piBounds.lo, 2 * piBounds.hi⟩
  | .halfPi => ⟨piBounds.lo / 2, piBounds.hi / 2⟩
  | .sqrt2 => .decimalUnit 141421356237309504880168872420969807856

/-- All named targets lie between 1 and 8. -/
def Constant.binade : Constant → ℤ
  | .halfPi | .sqrt2 => 0
  | .pi | .e => 1
  | .tau => 2

/-- Formats for which every named constant has a checked rounding cell. -/
def binaryFormats : List BinFormat :=
  [Interchange.e5m2.fmt, Interchange.bfloat16.fmt, .binary16, .binary32, .binary64,
   .x87Extended, .binary128]

/-- Uniqueness is by numeric value. Several encodings can have that same value. -/
def CloserIfDistinct (x : ℝ) (r s : ℚ) : Prop := s ≠ r → |(r : ℝ) - x| < |(s : ℝ) - x|

namespace Interval

def magnitude (i : Interval) (f : BinFormat) : ℚ := Precision.nearest f false i.lo

def BinaryOK (i : Interval) (f : BinFormat) : Prop :=
  0 ≤ i.lo ∧ i.lo < i.hi ∧ i.hi ≤ f.maxFinite ∧
    i.magnitude f = Precision.nearest f false i.hi

instance (i : Interval) (f : BinFormat) : Decidable (i.BinaryOK f) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Round a nonnegative enclosure directly to the requested interchange format. -/
def binary? (i : Interval) (F : Interchange) : Option (Binary F) :=
  if i.BinaryOK F.fmt then some (Binary.ofRatWith .nearestTiesToEven i.lo).value else none

/-- Reject ambiguous intervals and coefficient overflow. Signed targets are supported. -/
def fixed? (i : Interval) (F : FixedPoint.Format) : Option (FixedPoint.Number F) :=
  let n := F.roundedRaw .nearestTiesToEven i.lo
  if i.lo < i.hi ∧ n = F.roundedRaw .nearestTiesToEven i.hi then
    FixedPoint.Number.ofRaw? F n
  else none

end Interval

/-- The constants fit these formats. See `Constant.binary32_spec` and `binary64_spec`. -/
def Constant.binary32 (c : Constant) : Binary32 :=
  (Binary.ofRatWith .nearestTiesToEven c.bounds.lo).value

def Constant.binary64 (c : Constant) : Binary64 :=
  (Binary.ofRatWith .nearestTiesToEven c.bounds.lo).value

def Constant.f32 (c : Constant) : F32 := Binary32.equivF32 c.binary32

def Constant.f64 (c : Constant) : F64 := Binary64.equivF64 c.binary64

/-- A finite observation strictly closer than every distinct finite observation
of the same carrier. This does not require uniqueness of the encoding. -/
structure NearestValue {α : Type*} [GeneralView α] (x : ℝ) (a : α) (r : ℚ) : Prop where
  value : toValue a = Value.finite r
  best : ∀ y : ℝ, Representable α (Value.finite y) → y ≠ (r : ℝ) → |(r : ℝ) - x| < |y - x|

/-- Agreement with the real IEEE specification and strict optimality over all finite words. -/
structure BinaryCorrect (i : Interval) (x : ℝ) {F : Interchange} (a : Binary F) : Prop where
  decoded : a.datum = .fin false (i.magnitude F.fmt)
  rounded : F.fmt.grid.RoundMag .nearestTiesToEven false x (i.magnitude F.fmt : ℝ)
  error : |(i.magnitude F.fmt : ℝ) - x| < (i.error (i.magnitude F.fmt) : ℝ)
  nearest : NearestValue x a (i.magnitude F.fmt)

structure FixedCorrect (x : ℝ) {F : FixedPoint.Format} (a : FixedPoint.Number F) : Prop where
  rounded : a.raw = FlagSpec.roundInt .nearestTiesToEven (x / (F.step : ℝ))
  error : |a.toReal - x| < (F.step : ℝ) / 2
  nearest : NearestValue x a a.toRat

/-- Error budget at a chosen rational center, including the midpoint. -/
def Constant.ball (c : Constant) (r : ℚ) : Ball ℚ ℚ := ⟨r, c.bounds.error r⟩

/-- Encode the direct 64-significand-bit grid result with the explicit integer bit. -/
def Constant.extended80 (c : Constant) : X87Extended80 :=
  X87Extended80.ofFields (X87.encode (.fin false (c.bounds.magnitude .x87Extended)))

def Constant.supported80 (c : Constant) : Formats.Supported80 :=
  ⟨c.extended80, by cases c <;> decide +kernel⟩

/-- Use the decimal rounder's cohort for the lower endpoint. -/
def Constant.decimal (c : Constant) (F : DecimalFormat) : Ieee754.Decimal F :=
  (Ieee754.Decimal.roundWith F .nearestTiesToEven false c.bounds.lo).value

/-- A decimal certificate compares numeric values across all finite cohorts. -/
structure DecimalCorrect (i : Interval) (x : ℝ) {F : DecimalFormat}
    (a : Ieee754.Decimal F) (r : ℚ) : Prop where
  decoded : a.datum = .fin false r
  error : |(r : ℝ) - x| < (i.error r : ℝ)
  nearest : NearestValue x a r

end Silmaril.Numeric.Approx.Constants
