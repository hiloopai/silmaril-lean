module

public import Silmaril.Numeric.Ieee754.Std.Isa

/-!
# Concrete binary floating-point values

`Binary F` stores the whole interchange encoding. The operators use nearest,
ties to even, gradual underflow and a positive canonical quiet NaN for
arithmetic NaN results. The functions ending in `With` take a direction and
return the value together with the five IEEE flags. Tininess is
detected after rounding. There is no mutable environment.

Equality compares bits. Use `Binary.equal` for IEEE numeric equality.
-/

@[expose] public section

namespace Silmaril.Numeric.Ieee754

/-- A sign bit, biased exponent and trailing significand, indexed by their format. -/
structure Binary (F : Std.Interchange) where
  bits : BitVec (F.w + F.t + 1)
  deriving DecidableEq, Repr

abbrev Binary16 := Binary Std.Interchange.binary16
abbrev Binary32 := Binary Std.Interchange.binary32
abbrev Binary64 := Binary Std.Interchange.binary64
abbrev Binary128 := Binary Std.Interchange.binary128
abbrev BFloat16 := Binary Std.Interchange.bfloat16

/-- E5M2 with signed zeros, infinities and NaNs (bias 15). -/
def Std.Interchange.e5m2 : Std.Interchange := ⟨5, 2, by decide, by decide⟩

abbrev Float8E5M2 := Binary Std.Interchange.e5m2

/-- Lossless change of carrier, including both zeros and every NaN encoding. -/
def Binary32.equivF32 : Binary32 ≃ F32 where
  toFun x := ⟨UInt32.ofBitVec x.bits⟩
  invFun x := ⟨x.bits.toBitVec⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Like `Binary32.equivF32`, this identifies encodings only. -/
def Binary64.equivF64 : Binary64 ≃ F64 where
  toFun x := ⟨UInt64.ofBitVec x.bits⟩
  invFun x := ⟨x.bits.toBitVec⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace Binary

variable {F : Std.Interchange}

def fields (x : Binary F) : Std.Fields := .ofNat F.encoding x.bits.toNat

/-- Pack interchange fields. The exponent and fraction must fit for a lossless round trip. -/
def ofFields (F : Std.Interchange) (b : Std.Fields) : Binary F :=
  ⟨.ofNat _ (b.toNat F.encoding)⟩

/-- Decode the value and NaN signaling class. Payloads remain accessible in `bits`. -/
def datum (x : Binary F) : Std.Datum := F.decode x.fields

/-- Quiet numeric equality, discarding flags. Both zeros compare equal and NaNs are unordered. -/
def equal (x y : Binary F) : Bool := x.datum.compareValue y.datum == some .eq

/-- Deliver an exact outcome, retaining flags and encoding NaNs canonically. -/
def deliver (F : Std.Interchange) (mode : RoundingMode) (e : Std.Exact ℚ) : Result (Binary F) :=
  let p := Std.deliverQ F.fmt .afterRounding mode e
  ⟨ofFields F (F.encode p.1), p.2⟩

/-- Round a signed rational once. Rational zero gives positive zero. -/
def ofRatWith (mode : RoundingMode) (q : ℚ) : Result (Binary F) :=
  deliver F mode (.num (decide (q < 0)) |q|)

instance (n : Nat) : OfNat (Binary F) n := ⟨(ofRatWith .nearestTiesToEven n).value⟩

/-- The standard rational literal. `s` is true for a negative exponent. -/
abbrev scientificMagnitude (m : Nat) (s : Bool) (e : Nat) : ℚ :=
  OfScientific.ofScientific m s e

/-- Round once from a signed scientific input. The value sign `neg` is independent
of the exponent sign `s` and is preserved even for a zero mantissa. -/
def ofScientificWith (mode : RoundingMode) (neg : Bool) (m : Nat) (s : Bool) (e : Nat) :
    Result (Binary F) :=
  deliver F mode (.num neg (scientificMagnitude m s e))

/-- Lean's rational scientific literal is exact. The Boolean is the exponent sign. -/
instance : OfScientific (Binary F) where
  ofScientific m s e := (ofScientificWith .nearestTiesToEven false m s e).value

/-- Negation toggles only the sign bit, including on zeros and signaling NaNs. -/
instance : Neg (Binary F) := ⟨fun x => ⟨x.bits ^^^ BitVec.ofNat _ (2 ^ (F.w + F.t))⟩⟩

/-! ## Arithmetic with a designated destination

Each `To` operation decodes its operands in their own formats, then delivers
once to `D`. The optional last argument sets the rounding direction.
The result includes all five flags even when using the default direction. -/

def addTo {G : Std.Interchange} (D : Std.Interchange) (x : Binary F) (y : Binary G)
    (mode : RoundingMode := .nearestTiesToEven) : Result (Binary D) :=
  deliver D mode (Std.exactAdd mode x.datum y.datum)

def subTo {G : Std.Interchange} (D : Std.Interchange) (x : Binary F) (y : Binary G)
    (mode : RoundingMode := .nearestTiesToEven) : Result (Binary D) :=
  deliver D mode (Std.exactSub mode x.datum y.datum)

def mulTo {G : Std.Interchange} (D : Std.Interchange) (x : Binary F) (y : Binary G)
    (mode : RoundingMode := .nearestTiesToEven) : Result (Binary D) :=
  deliver D mode (Std.exactMul x.datum y.datum)

def divTo {G : Std.Interchange} (D : Std.Interchange) (x : Binary F) (y : Binary G)
    (mode : RoundingMode := .nearestTiesToEven) : Result (Binary D) :=
  deliver D mode (Std.exactDiv x.datum y.datum)

def fmaTo {G H : Std.Interchange} (D : Std.Interchange) (x : Binary F) (y : Binary G) (z : Binary H)
    (mode : RoundingMode := .nearestTiesToEven) : Result (Binary D) :=
  deliver D mode (Std.exactFma true mode x.datum y.datum z.datum)

def sqrtTo (D : Std.Interchange) (x : Binary F)
    (mode : RoundingMode := .nearestTiesToEven) : Result (Binary D) :=
  let p := Std.sqrtQ D.fmt .afterRounding mode x.datum
  ⟨ofFields D (D.encode p.1), p.2⟩

/-! ## Same-format arithmetic -/

def addWith (mode : RoundingMode) (x y : Binary F) : Result (Binary F) :=
  deliver F mode (Std.exactAdd mode x.datum y.datum)

def subWith (mode : RoundingMode) (x y : Binary F) : Result (Binary F) :=
  deliver F mode (Std.exactSub mode x.datum y.datum)

def mulWith (mode : RoundingMode) (x y : Binary F) : Result (Binary F) :=
  deliver F mode (Std.exactMul x.datum y.datum)

def divWith (mode : RoundingMode) (x y : Binary F) : Result (Binary F) :=
  deliver F mode (Std.exactDiv x.datum y.datum)

instance : Add (Binary F) := ⟨fun x y => (addWith .nearestTiesToEven x y).value⟩
instance : Sub (Binary F) := ⟨fun x y => (subWith .nearestTiesToEven x y).value⟩
instance : Mul (Binary F) := ⟨fun x y => (mulWith .nearestTiesToEven x y).value⟩
instance : Div (Binary F) := ⟨fun x y => (divWith .nearestTiesToEven x y).value⟩

/-- Round the exact product plus the addend once. Infinity times zero signals
invalid even with a quiet NaN addend (the RISC-V choice in IEEE 754-2019 §7.2). -/
def fmaWith (mode : RoundingMode) (x y z : Binary F) : Result (Binary F) :=
  deliver F mode (Std.exactFma true mode x.datum y.datum z.datum)

/-- Fused multiply-add, nearest with ties to even. -/
def fma (x y z : Binary F) : Binary F := (fmaWith .nearestTiesToEven x y z).value

/-- Round the real square root using the core's integer square root and squared comparisons.
Negative zero is preserved. Negative nonzero numbers signal invalid. -/
def sqrtWith (mode : RoundingMode) (x : Binary F) : Result (Binary F) :=
  let p := Std.sqrtQ F.fmt .afterRounding mode x.datum
  ⟨ofFields F (F.encode p.1), p.2⟩

/-- Square root, nearest with ties to even. -/
def sqrt (x : Binary F) : Binary F := (sqrtWith .nearestTiesToEven x).value

/-- Round directly to the destination format, preserving zero signs.
Even a same-format conversion canonicalizes NaNs and signals on signaling NaNs. -/
def convertWith {G : Std.Interchange} (mode : RoundingMode) (x : Binary F) : Result (Binary G) :=
  deliver G mode (Std.exactConvert x.datum)

/-- Format conversion, nearest with ties to even. The result type selects the destination. -/
def convert {G : Std.Interchange} (x : Binary F) : Binary G :=
  (convertWith .nearestTiesToEven x).value

/-! ## Same-format operations and integers -/

/-- IEEE remainder uses the nearest-even integer quotient, independently of
any ambient rounding direction. This differs from a truncating remainder. -/
def remainderResult (x y : Binary F) : Result (Binary F) :=
  deliver F .nearestTiesToEven (Std.exactRem x.datum y.datum)

def remainder (x y : Binary F) : Binary F := (remainderResult x y).value

/-- With `exact = true`, signal inexact when rounding to an integer changes
the operand. Fixed-direction forms use `false`. Delivery flags are retained. -/
def roundToIntegralWith (mode : RoundingMode) (exact : Bool) (x : Binary F) : Result (Binary F) :=
  let p := Std.exactRoundToIntegral mode x.datum
  let r := deliver F mode p.1
  ⟨r.value, { r.flags with inexact := r.flags.inexact || (exact && p.2) }⟩

def roundToIntegral (x : Binary F) : Binary F :=
  (roundToIntegralWith .nearestTiesToEven false x).value

def ofIntWith (mode : RoundingMode) (n : ℤ) : Result (Binary F) :=
  deliver F mode (Std.exactOfInt n)

def ofInt (n : ℤ) : Binary F := (ofIntWith .nearestTiesToEven n).value

/-- Round first, then check the destination interval. The caller chooses the
integer result on invalid inputs and whether to signal inexact on valid ones. -/
def toIntWith (mode : RoundingMode) (policy : Std.IntOverflowPolicy) (t : Std.IntFormat)
    (exact : Bool) (x : Binary F) : Result ℤ :=
  let p := Std.toInt policy t mode exact x.datum
  ⟨p.1, p.2⟩

def toInt (policy : Std.IntOverflowPolicy) (t : Std.IntFormat) (x : Binary F) : ℤ :=
  (toIntWith .nearestTiesToEven policy t false x).value

/-- The exponent is an integer. Neither the power of two nor the product is
rounded before delivery. Zero, infinities and NaNs need no power computation. -/
def exactScaleB (x : Std.Datum) (n : ℤ) : Std.Exact ℚ :=
  match x with
  | .fin s m => .num s (if m = 0 then 0 else m * 2 ^ n)
  | .inf s => .inf s false
  | .nan signaling => .nan signaling

def scaleBWith (mode : RoundingMode) (x : Binary F) (n : ℤ) : Result (Binary F) :=
  deliver F mode (exactScaleB x.datum n)

def scaleB (x : Binary F) (n : ℤ) : Binary F := (scaleBWith .nearestTiesToEven x n).value

/-- Floating-result logB uses the exponent of the normalized magnitude,
including for subnormals. Either signed zero gives negative infinity. -/
def exactLogB : Std.Datum → Std.Exact ℚ
  | .fin _ m => if m = 0 then .inf true true else Std.exactOfInt (Std.Grid.floorLog2 m)
  | .inf _ => .inf false false
  | .nan signaling => .nan signaling

def logBResult (x : Binary F) : Result (Binary F) :=
  deliver F .nearestTiesToEven (exactLogB x.datum)

def logB (x : Binary F) : Binary F := (logBResult x).value

/-- Integer-result logB, with an explicit invalid-result policy. The exponent
is checked directly without rounding it to the input's floating format. -/
def logBInt (policy : Std.IntOverflowPolicy) (t : Std.IntFormat) (x : Binary F) : Result ℤ :=
  let invalid : Std.IntInvalid → Result ℤ := fun reason => ⟨policy t reason, { invalidOperation := true }⟩
  match x.datum with
  | .nan _ => invalid .nan
  | .inf _ => invalid .posOverflow
  | .fin _ m =>
    if m = 0 then invalid .negOverflow else
    let e := Std.Grid.floorLog2 m
    if e < t.lo then invalid .negOverflow
    else if t.hi < e then invalid .posOverflow
    else .pure e

/-- Quiet or signaling numeric comparison. `none` means unordered. -/
def compareOp (signaling : Bool) (x y : Binary F) : Result (Option Ordering) :=
  let p := Std.compareOp signaling x.datum y.datum
  ⟨p.1, p.2⟩

/-- These sign operations preserve every exponent and fraction bit, including
the payload and signaling state of a NaN. They raise no exceptions. -/
def copySign (x y : Binary F) : Binary F :=
  if x.fields.sign = y.fields.sign then x else -x

def abs (x : Binary F) : Binary F := if x.fields.sign then -x else x

/-! ## Adjacent values and ordering -/

/-- Index in the signless encoding space. Infinities separate the finite range from NaNs. -/
def magnitudeIndex (x : Binary F) : ℕ := x.fields.exp * 2 ^ F.t + x.fields.frac

def infinityIndex (F : Std.Interchange) : ℕ := F.expMax * 2 ^ F.t

/-- The index must be less than `2^(F.w + F.t)` for lossless packing. -/
def ofMagnitudeIndex (F : Std.Interchange) (neg : Bool) (i : ℕ) : Binary F :=
  ofFields F ⟨neg, i / 2 ^ F.t, i % 2 ^ F.t⟩

/-- Signed encoding index, identifying the two zeros. Numeric order only applies to non-NaNs. -/
def numericRank (x : Binary F) : ℤ :=
  if x.fields.sign then -(x.magnitudeIndex : ℤ) else x.magnitudeIndex

/-- Separate the zeros and reverse the encoding order for negative values, including NaNs. -/
def orderKey (x : Binary F) : ℤ :=
  if x.fields.sign then -(x.magnitudeIndex : ℤ) - 1 else x.magnitudeIndex

def totalOrder (x y : Binary F) : Bool := decide (x.orderKey ≤ y.orderKey)

def totalOrderMag (x y : Binary F) : Bool := decide (x.magnitudeIndex ≤ y.magnitudeIndex)

/-- Move toward the selected infinity. The step across zero keeps the sign
of the nonzero input. From either zero, step to the least subnormal of
the selected sign. Only signaling NaNs raise a flag. -/
def nextResult (negative : Bool) (x : Binary F) : Result (Binary F) :=
  let i := x.magnitudeIndex
  if infinityIndex F < i then
    deliver F .nearestTiesToEven (.nan (!F.isQuiet x.fields))
  else if i = 0 then
    .pure (ofMagnitudeIndex F negative 1)
  else
    let j := if x.fields.sign = negative then min (i + 1) (infinityIndex F) else i - 1
    .pure (ofMagnitudeIndex F x.fields.sign j)

def nextUp (x : Binary F) : Binary F := (nextResult false x).value
def nextDown (x : Binary F) : Binary F := (nextResult true x).value

/-- IEEE 754-2019 §9.6. Number variants prefer a number to a NaN.
Magnitude variants break ties by the corresponding signed extremum. -/
inductive Extremum where
  | minimum | maximum | minimumNumber | maximumNumber
  | minimumMagnitude | maximumMagnitude | minimumMagnitudeNumber | maximumMagnitudeNumber
  deriving DecidableEq, Repr

def Extremum.isMax : Extremum → Bool
  | .maximum | .maximumNumber | .maximumMagnitude | .maximumMagnitudeNumber => true
  | _ => false

def Extremum.byMagnitude : Extremum → Bool
  | .minimumMagnitude | .maximumMagnitude | .minimumMagnitudeNumber | .maximumMagnitudeNumber => true
  | _ => false

def Extremum.rule : Extremum → Std.MinMaxRule
  | .minimumNumber | .maximumNumber | .minimumMagnitudeNumber | .maximumMagnitudeNumber =>
    .minimumNumber2019
  | _ => .minimum2019

/-- Use the core's 2019 rules for NaNs, signed order and ties. Only the
unequal-magnitude numeric branch needs a separate choice. -/
def extremumResult (op : Extremum) (x y : Binary F) : Result (Binary F) :=
  if op.byMagnitude && !F.isNaN x.fields && !F.isNaN y.fields &&
      x.magnitudeIndex != y.magnitudeIndex then
    .pure (if decide (x.magnitudeIndex < y.magnitudeIndex) == op.isMax then y else x)
  else
    let p := Std.minMax F.encoding (fun _ => F.encoding.defaultNaN false)
      op.rule op.isMax x.fields y.fields
    ⟨ofFields F p.1, p.2⟩

def extremum (op : Extremum) (x y : Binary F) : Binary F := (extremumResult op x y).value

end Binary
end Silmaril.Numeric.Ieee754
