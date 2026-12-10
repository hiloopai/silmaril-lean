module

public import Silmaril.Numeric.Exact.Defs
public import Silmaril.Numeric.Ieee754.Decimal
public import Silmaril.Numeric.Ieee754.Std.Ops

/-!
# Decimal floating-point representations, conversion and arithmetic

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

/-! ## Decimal arithmetic (IEEE 754-2019 §§5.2, 5.4.1, 6, 7) -/

/-- A choice of quiet diagnostic, independent of the invalid-operation flag. -/
inductive NaNPolicy where
  | first | canonical
  deriving DecidableEq, Repr

/-- The default preserves the first NaN's sign and payload and signals invalid for
`fma(∞, 0, qNaN)`. Signaling operands always raise invalid in arithmetic. -/
structure Policy where
  nan : NaNPolicy := .first
  infZeroQNaN : Std.FmaInfZeroQNaN := true
  deriving DecidableEq, Repr

def canonicalNaN (F : DecimalFormat) : Decimal F :=
  .nan false false ⟨0, by cases F <;> decide +kernel⟩

def quietNaN (p : NaNPolicy) (xs : List (Decimal F)) : Decimal F :=
  match p with
  | .canonical => canonicalNaN F
  | .first =>
    match xs.find? (fun x => x.datum.isNaN) with
    | some (.nan neg _ payload) => .nan neg false payload
    | _ => canonicalNaN F

/-- Only finite operands supply a quantum. Zero here for specials is a placeholder. -/
def exponent : Decimal F → Int
  | .finite _ n _ => n.exponent
  | _ => 0

/-- A finite dividend divided by infinity gives a signed zero at the least quantum. -/
def divExponent (x y : Decimal F) : Int :=
  match y with
  | .inf _ => F.qmin
  | _ => x.exponent - y.exponent

/-- Start at the finest quantum and remove only as many trailing zeros as
the preferred exponent permits. Zero can move directly to any fitting exponent. -/
def prefer (F : DecimalFormat) (q : Int) (n : Number) : Number :=
  let target := max F.qmin (min F.qmax q)
  if n.coefficient = 0 then ⟨0, target⟩
  else trim (target - n.exponent).toNat n

def withPreferred (q : Int) (out : Result (Decimal F)) : Result (Decimal F) :=
  if out.flags.inexact then out else
  match out.value with
  | .finite neg n _ =>
    let m := prefer F q n
    if h : F.Fits m then ⟨.finite neg m h, out.flags⟩ else out
  | _ => out

/-- Exact results minimize exponent distance over the entire cohort. Inexact results
use the smallest possible exponent, including at zero and on finite overflow. -/
def Cohort (q : Int) (out : Result (Decimal F)) : Prop :=
  match out.value with
  | .finite _ n _ => ∀ m, F.Fits m → m.value = n.value →
    if out.flags.inexact then n.exponent ≤ m.exponent
    else (n.exponent - q).natAbs ≤ (m.exponent - q).natAbs
  | _ => True

/-- One decimal rounding after the exact operation, followed by exact cohort selection. -/
def deliver (mode : RoundingMode) (p : NaNPolicy) (xs : List (Decimal F)) (q : Int) :
    Std.Exact ℚ → Result (Decimal F)
  | .nan inv => ⟨quietNaN p xs, { invalidOperation := inv }⟩
  | .inf neg dz => ⟨.inf neg, { divisionByZero := dz }⟩
  | .num neg x => withPreferred q (roundWith F mode neg |x|)

/-- The numerical and representation contracts are separate. -/
def Deliver (mode : RoundingMode) (p : NaNPolicy) (xs : List (Decimal F)) (q : Int)
    (exact : Std.Exact ℚ) (out : Result (Decimal F)) : Prop :=
  match exact with
  | .nan inv => out.value.datum = .nan false ∧ out.value = quietNaN p xs ∧
    out.flags = { invalidOperation := inv }
  | .inf neg dz => out = ⟨.inf neg, { divisionByZero := dz }⟩
  | .num neg x => RoundSpec F mode neg |x| out ∧ Cohort q out

/-- Quiet sign-bit operation (§5.5.1), including for signaling NaNs. -/
def negate (x : Decimal F) : Result (Decimal F) := .pure (-x)

def addWith (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) : Result (Decimal F) :=
  deliver mode p.nan [x, y] (min x.exponent y.exponent) (Std.exactAdd mode x.datum y.datum)

def subWith (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) : Result (Decimal F) :=
  deliver mode p.nan [x, y] (min x.exponent y.exponent) (Std.exactSub mode x.datum y.datum)

def mulWith (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) : Result (Decimal F) :=
  deliver mode p.nan [x, y] (x.exponent + y.exponent) (Std.exactMul x.datum y.datum)

def divWith (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) : Result (Decimal F) :=
  deliver mode p.nan [x, y] (divExponent x y) (Std.exactDiv x.datum y.datum)

/-- The unrounded product participates in both the sum and the preferred exponent. -/
def fmaWith (mode : RoundingMode) (x y z : Decimal F) (p : Policy := {}) : Result (Decimal F) :=
  deliver mode p.nan [x, y, z] (min (x.exponent + y.exponent) z.exponent)
    (Std.exactFma p.infZeroQNaN mode x.datum y.datum z.datum)

instance : Add (Decimal F) := ⟨fun x y => (addWith .nearestTiesToEven x y).value⟩
instance : Sub (Decimal F) := ⟨fun x y => (subWith .nearestTiesToEven x y).value⟩
instance : Mul (Decimal F) := ⟨fun x y => (mulWith .nearestTiesToEven x y).value⟩
instance : Div (Decimal F) := ⟨fun x y => (divWith .nearestTiesToEven x y).value⟩

def fma (x y z : Decimal F) : Decimal F := (fmaWith .nearestTiesToEven x y z).value

/-! ## Remainder and rounding to an integer (§§5.3.1, 5.9) -/

def remExponent (x y : Decimal F) : Int :=
  match y with
  | .inf _ => x.exponent
  | _ => min x.exponent y.exponent

/-- IEEE remainder, using the integer nearest to the exact quotient, ties to even. -/
def remainderWith (x y : Decimal F) (p : Policy := {}) : Result (Decimal F) :=
  deliver .nearestTiesToEven p.nan [x, y] (remExponent x y) (Std.exactRem x.datum y.datum)

def remainder (x y : Decimal F) : Decimal F := (remainderWith x y).value

/-- `signalInexact` selects roundToIntegralExact. The sign survives rounding to zero. -/
def roundToIntegralWith (mode : RoundingMode) (signalInexact : Bool) (x : Decimal F)
    (p : Policy := {}) : Result (Decimal F) :=
  let (e, changed) := Std.exactRoundToIntegral mode x.datum
  let out := deliver mode p.nan [x] (max x.exponent 0) e
  { out with flags := { out.flags with inexact := signalInexact && changed } }

def roundToIntegral (x : Decimal F) : Decimal F :=
  (roundToIntegralWith .nearestTiesToEven false x).value

/-- A numerical outcome is delivered exactly at the requested exponent, with only
the explicitly requested inexact flag. Special outcomes use the ordinary policy. -/
def ExactDelivery (p : NaNPolicy) (xs : List (Decimal F)) (q : Int) (inexact : Bool)
    (e : Std.Exact ℚ) (out : Result (Decimal F)) : Prop :=
  match e with
  | .num neg x => out.value.datum = .fin neg x ∧ out.value.exponent = q ∧
    out.flags = { inexact := inexact }
  | _ => Deliver .nearestTiesToEven p xs q e out

/-! ## Square root (§5.4.1) -/

/-- For positive finite inputs the root is always normal in these formats. -/
def sqrtQexp (F : DecimalFormat) (x : ℚ) : Int :=
  Int.log 10 x / 2 - (F.prec : Int) + 1

def sqrtDown (F : DecimalFormat) (x : ℚ) : Number :=
  let q := sqrtQexp F x
  ⟨Nat.sqrt ⌊x / power q ^ 2⌋₊, q⟩

/-- Compare with the exact midpoint by squaring, without approximating the root. -/
def sqrtChoose (mode : RoundingMode) (x : ℚ) (d u : Number) : Number :=
  Std.pickBy mode false (4 * x < (d.value + u.value) ^ 2)
    ((d.value + u.value) ^ 2 < 4 * x) (d.coefficient % 2 = 0) d u

/-- The overflow branch is unreachable for positive magnitudes in this format. -/
def sqrtPositive (F : DecimalFormat) (mode : RoundingMode) (n : Number) : Result (Decimal F) :=
  let d := sqrtDown F n.value
  let u := if d.value ^ 2 = n.value then d else step F d
  let r := sqrtChoose mode n.value d u
  if h : F.Fits r then
    withPreferred (n.exponent / 2)
      ⟨.finite false r h, { inexact := decide (r.value ^ 2 ≠ n.value) }⟩
  else overflow F mode false

def sqrtWith (mode : RoundingMode) (x : Decimal F) (p : Policy := {}) : Result (Decimal F) :=
  let special := deliver mode p.nan [x] (x.exponent / 2)
  match x with
  | .nan _ s _ => special (.nan s)
  | .inf neg => if neg then special (.nan true) else special (.inf false false)
  | .finite neg n _ =>
    if n.value = 0 then special (.num neg 0)
    else if neg then special (.nan true) else sqrtPositive F mode n

def sqrt (x : Decimal F) : Decimal F := (sqrtWith .nearestTiesToEven x).value

/-- Neighbors of the nonnegative root, specified by order of squares on the entire grid. -/
def SqrtBracket (F : DecimalFormat) (x : ℚ) (d u : Number) : Prop :=
  F.Fits d ∧ F.Fits u ∧ power F.emin ≤ d.value ∧
  d.value ^ 2 ≤ x ∧ x ≤ u.value ^ 2 ∧
  (∀ m, F.Admits m → m.value ^ 2 ≤ x → m.value ≤ d.value) ∧
  (∀ m, F.Admits m → x ≤ m.value ^ 2 → u.value ≤ m.value) ∧
  d.exponent = sqrtQexp F x

def SqrtSpec (mode : RoundingMode) (p : NaNPolicy) (x : Decimal F) (out : Result (Decimal F)) : Prop :=
  let q := x.exponent / 2
  let special := Deliver mode p [x] q
  match x.datum with
  | .nan s => special (.nan s) out
  | .inf neg => if neg then special (.nan true) out else special (.inf false false) out
  | .fin neg m =>
    if m = 0 then out.value.datum = .fin neg 0 ∧ out.value.exponent = q ∧ out.flags = Flags.empty
    else if neg then special (.nan true) out
    else ∃ d u, SqrtBracket F m d u ∧
      let r := (sqrtChoose mode m d u).value
      out.value.datum = .fin false r ∧ out.flags = { inexact := decide (r ^ 2 ≠ m) } ∧
      Cohort q out

/-! ## Quantization, scaling and quantum comparison -/

/-- Quiet for signaling NaNs. All NaNs form one class, as do both infinities. -/
def sameQuantum : Decimal F → Decimal F → Bool
  | .finite _ x _, .finite _ y _ => x.exponent == y.exponent
  | .inf _, .inf _ | .nan .., .nan .. => true
  | _, _ => false

/-- Round directly to the second operand's exponent. A coefficient that
doesn't fit signals invalid. Quantize never signals underflow or overflow. -/
def quantizeWith (mode : RoundingMode) (x y : Decimal F) (p : Policy := {}) : Result (Decimal F) :=
  let failure := fun inv => deliver mode p.nan [x, y] 0 (.nan inv)
  match x, y with
  | .finite b n _, .finite _ m _ =>
    let t := n.value / power m.exponent
    let r : Number := ⟨Std.roundIntMag mode b t, m.exponent⟩
    if h : F.Fits r then ⟨.finite b r h, { inexact := decide (r.value ≠ n.value) }⟩
    else failure true
  | .inf _, .inf _ => .pure x
  | .nan .., _ | _, .nan .. => failure (x.datum.isSignaling || y.datum.isSignaling)
  | _, _ => failure true

def quantize (x y : Decimal F) : Decimal F := (quantizeWith .nearestTiesToEven x y).value

/-- Choose between the two neighboring integer multiples of the requested quantum,
even when the chosen coefficient is too large. Never change quantum to make it fit. -/
def QuantizeSpec (mode : RoundingMode) (p : NaNPolicy) (x y : Decimal F)
    (out : Result (Decimal F)) : Prop :=
  let failure := fun inv => Deliver mode p [x, y] 0 (.nan inv) out
  match x, y with
  | .finite b n _, .finite _ m _ =>
    let u := power m.exponent
    let t := n.value / u
    let c := Std.pick mode b (⌊t⌋₊ % 2 = 0) t (⌊t⌋₊ : ℚ) (⌈t⌉₊ : ℚ)
    if c < F.limit then out.value.datum = .fin b (c * u) ∧ sameQuantum out.value y ∧
      out.flags = { inexact := decide (c * u ≠ n.value) }
    else failure true
  | .inf _, .inf _ => out = .pure x
  | .nan .., _ | _, .nan .. => failure (x.datum.isSignaling || y.datum.isSignaling)
  | _, _ => failure true

/-- The scale factor is the exact radix power, without a bounded intermediate. -/
def exactScaleB (x : Decimal F) (k : Int) : Std.Exact ℚ :=
  match x.datum with
  | .nan s => .nan s
  | .inf neg => .inf neg false
  | .fin neg m => .num neg (m * power k)

def scaleBWith (mode : RoundingMode) (x : Decimal F) (k : Int) (p : Policy := {}) :
    Result (Decimal F) :=
  deliver mode p.nan [x] (x.exponent + k) (exactScaleB x k)

def scaleB (x : Decimal F) (k : Int) : Decimal F := (scaleBWith .nearestTiesToEven x k).value

end Decimal
end Silmaril.Numeric.Ieee754
