module

public import Silmaril.Numeric.Exact.Defs
public import Silmaril.Numeric.Ieee754.Decimal
public import Silmaril.Numeric.Ieee754.Std.Ops

/-!
# Decimal floating-point representations and conversion

Finite representations retain the sign and the existing `Decimal.Number`
(coefficient and quantum exponent). Structural equality distinguishes cohort
members. The carrier is independent of BID and DPD bit encodings. See the
[decimal guide](../../../../docs/projects/numerics/ieee754-decimal.md).
-/

@[expose] public section

namespace Silmaril.Numeric.Ieee754

/-- IEEE 754-2019 §3.6, Table 3.6. -/
inductive DecimalFormat where
  | decimal32 | decimal64 | decimal128
  deriving DecidableEq, Repr

namespace DecimalFormat

def prec : DecimalFormat → Nat
  | .decimal32 => 7
  | .decimal64 => 16
  | .decimal128 => 34

def emax : DecimalFormat → Int
  | .decimal32 => 96
  | .decimal64 => 384
  | .decimal128 => 6144

variable (F : DecimalFormat)

def emin : Int := 1 - F.emax
def qmin : Int := F.emin - (F.prec : Int) + 1
def qmax : Int := F.emax - (F.prec : Int) + 1
def limit : Nat := 10 ^ F.prec
def leading : Nat := 10 ^ (F.prec - 1)

/-- Magnitude grid with no upper exponent bound, for deciding overflow after rounding. -/
def Admits (n : Decimal.Number) : Prop :=
  n.coefficient < F.limit ∧ F.qmin ≤ n.exponent

def Fits (n : Decimal.Number) : Prop := F.Admits n ∧ n.exponent ≤ F.qmax

instance (n : Decimal.Number) : Decidable (F.Fits n) :=
  inferInstanceAs (Decidable ((n.coefficient < F.limit ∧ F.qmin ≤ n.exponent) ∧
    n.exponent ≤ F.qmax))

def maxFinite : Decimal.Number := ⟨F.limit - 1, F.qmax⟩

theorem maxFinite_fits : F.Fits F.maxFinite := by cases F <;> decide +kernel

end DecimalFormat

/-- A decimal representation. The NaN diagnostic is a number of at most p−1 digits. -/
inductive Decimal (F : DecimalFormat) where
  | finite (negative : Bool) (number : Decimal.Number) (valid : F.Fits number)
  | inf (negative : Bool)
  | nan (negative signaling : Bool) (payload : Fin F.leading)
  deriving DecidableEq, Repr

abbrev Decimal32 := Decimal .decimal32
abbrev Decimal64 := Decimal .decimal64
abbrev Decimal128 := Decimal .decimal128

namespace Decimal

variable {F : DecimalFormat}

/-- Check exactly the supplied cohort member. Never round, rescale or trim. -/
def ofNumber? (neg : Bool) (n : Number) : Option (Decimal F) :=
  if h : F.Fits n then some (.finite neg n h) else none

/-- Value-level view for the standard operations. Forgets quantum and NaN sign/payload. -/
def datum : Decimal F → Std.Datum
  | .finite neg n _ => .fin neg n.value
  | .inf neg => .inf neg
  | .nan _ signaling _ => .nan signaling

/-- Project finite values to exact decimals, forgetting quantum and the sign of zero. -/
def toExact? : Decimal F → Option Exact.Decimal
  | .finite neg n _ =>
    some (Exact.Decimal.ofScaled (if neg then -(n.coefficient : Int) else n.coefficient) n.exponent)
  | _ => none

/-- Quiet numerical equality without flags. NaNs are unordered. -/
def equal (x y : Decimal F) : Bool := x.datum.compareValue y.datum == some .eq

instance : Neg (Decimal F) where
  neg
    | .finite neg n h => .finite (!neg) n h
    | .inf neg => .inf (!neg)
    | .nan neg s p => .nan (!neg) s p

/-- Finest exponent at the input's decade, including gradual underflow. -/
def qexp (F : DecimalFormat) (x : ℚ) : Int :=
  if x = 0 then F.qmin else max F.qmin (Int.log 10 x - (F.prec : Int) + 1)

def down (F : DecimalFormat) (x : ℚ) : Number :=
  let q := qexp F x
  let t := x / power q
  ⟨t.num.toNat / t.den, q⟩

/-- Increment at the current quantum, carrying into the next decade when necessary. -/
def step (F : DecimalFormat) (d : Number) : Number :=
  if d.coefficient + 1 = F.limit then ⟨F.leading, d.exponent + 1⟩
  else ⟨d.coefficient + 1, d.exponent⟩

def choose (mode : RoundingMode) (neg : Bool) (x : ℚ) (d u : Number) : Number :=
  Std.pickBy mode neg (x - d.value < u.value - x) (u.value - x < x - d.value)
    (d.coefficient % 2 = 0) d u

def overflow (F : DecimalFormat) (mode : RoundingMode) (neg : Bool) : Result (Decimal F) :=
  let v := if Rounding.overflowToInfinity mode (if neg then .negative else .positive)
    then .inf neg else .finite neg F.maxFinite F.maxFinite_fits
  ⟨v, { overflow := true, inexact := true }⟩

/-- Decimal tininess is detected before rounding (§7.5). Exact subnormals raise no flags. -/
def finiteFlags (F : DecimalFormat) (x r : ℚ) : Flags :=
  { inexact := decide (r ≠ x), underflow := decide (r ≠ x ∧ x < power F.emin) }

/-- Round a nonnegative magnitude. Parity is tested at the input quantum, before a carry. -/
def roundWith (F : DecimalFormat) (mode : RoundingMode) (neg : Bool) (x : ℚ) :
    Result (Decimal F) :=
  let d := down F x
  let u := if d.value = x then d else step F d
  let r := choose mode neg x d u
  if h : F.Fits r then ⟨.finite neg r h, finiteFlags F x r.value⟩
  else overflow F mode neg

/-- Move an excessive exponent down exactly. Zero can also move up to the lower bound. -/
def clamp (F : DecimalFormat) (n : Number) : Number :=
  if n.coefficient = 0 then ⟨0, max F.qmin (min F.qmax n.exponent)⟩
  else if F.qmax < n.exponent then
    ⟨n.coefficient * 10 ^ (n.exponent - F.qmax).toNat, F.qmax⟩
  else n

/-- Retain the input quantum when possible. Otherwise clamp exactly or round once. -/
def ofNumberWith (mode : RoundingMode) (neg : Bool) (n : Number) : Result (Decimal F) :=
  let preferred := clamp F n
  if h : F.Fits preferred then .pure (.finite neg preferred h)
  else roundWith F mode neg n.value

/-- Rationals have no preferred quantum. Use full precision for nonzero inputs and +0E0 for zero. -/
def ofRatWith (mode : RoundingMode) (x : ℚ) : Result (Decimal F) :=
  if x = 0 then ofNumberWith mode false ⟨0, 0⟩
  else roundWith F mode (decide (x < 0)) |x|

def ofExactWith (mode : RoundingMode) (x : Exact.Decimal) : Result (Decimal F) :=
  ofRatWith mode x.toRat

/-- Accept a rational only if its value is exactly representable. Uses the cohort of `ofRatWith`. -/
def ofRat? (x : ℚ) : Option (Decimal F) :=
  let r := ofRatWith .nearestTiesToEven x
  if r.flags.inexact then none else some r.value

def ofExact? (x : Exact.Decimal) : Option (Decimal F) := ofRat? x.toRat

/-- Signed scientific input. `s` marks a negative exponent, `neg` a negative value. -/
def ofScientificWith (mode : RoundingMode) (neg : Bool) (m : Nat) (s : Bool) (e : Nat) :
    Result (Decimal F) :=
  ofNumberWith mode neg ⟨m, if s then -(e : Int) else e⟩

/-- Error at the input's finest quantum. The two infinities direct the *signed* result. -/
def ErrorBound (F : DecimalFormat) (mode : RoundingMode) (neg : Bool) (x r : ℚ) : Prop :=
  let err := Std.signed neg r - Std.signed neg x
  let spacing := power (qexp F x)
  match mode with
  | .nearestTiesToEven | .nearestTiesToAway => |err| ≤ spacing / 2
  | .towardZero => r ≤ x ∧ |err| < spacing
  | .towardNegative => err ≤ 0 ∧ |err| < spacing
  | .towardPositive => 0 ≤ err ∧ |err| < spacing

instance (n : Nat) : OfNat (Decimal F) n :=
  ⟨(ofNumberWith .nearestTiesToEven false ⟨n, 0⟩).value⟩

/-- Lean supplies the mantissa and exponent sign separately. Unary minus flips the value sign. -/
instance : OfScientific (Decimal F) where
  ofScientific m s e :=
    (ofScientificWith .nearestTiesToEven false m s e).value

/-- Greatest lower and least upper magnitudes across *all* admissible quantum exponents. -/
def Bracket (F : DecimalFormat) (x : ℚ) (d u : Number) : Prop :=
  F.Admits d ∧ F.Admits u ∧ d.value ≤ x ∧ x ≤ u.value ∧
  (∀ n, F.Admits n → n.value ≤ x → n.value ≤ d.value) ∧
  (∀ n, F.Admits n → x ≤ n.value → u.value ≤ n.value) ∧
  (d.value ≠ u.value → d.exponent = qexp F x)

/-- Numerical rounding and flag contract. Cohort preservation is a separate law. -/
def RoundSpec (F : DecimalFormat) (mode : RoundingMode) (neg : Bool) (x : ℚ)
    (out : Result (Decimal F)) : Prop :=
  ∃ d u, Bracket F x d u ∧
    let r := Std.pick mode neg (d.coefficient % 2 = 0) x d.value u.value
    if F.maxFinite.value < r then out = overflow F mode neg
    else out.value.datum = .fin neg r ∧ out.flags = finiteFlags F x r

end Decimal
end Silmaril.Numeric.Ieee754
