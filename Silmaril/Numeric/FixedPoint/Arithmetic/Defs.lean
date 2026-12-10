module

public import Silmaril.Numeric.FixedPoint.Defs
public import Silmaril.Numeric.Ieee754.Flags.Sqrt

/-! # Arithmetic on binary fixed-point words

Each input keeps its own format. The caller always supplies the destination
and rounding direction. Overflow is checked unless explicitly overridden.
-/

@[expose] public section

namespace Silmaril.Numeric.FixedPoint

open Ieee754 (RoundingMode)

inductive Overflow where
  | checked | wrapping | saturating
  deriving DecidableEq, Repr

inductive Error where
  | overflow | divisionByZero | negativeSqrt
  deriving DecidableEq, Repr

namespace Number

variable {A B C : Format}

/-- Apply a storage policy to an unbounded coefficient. -/
def narrow (G : Format) (r : Int) (policy : Overflow := .checked) : Except Error (Number G) :=
  match policy with
  | .checked =>
    match ofRaw? G r with
    | some x => .ok x
    | none => .error .overflow
  | .wrapping => .ok (ofRawWrapping G r)
  | .saturating => .ok (ofRawSaturating G r)

/-- Shared final rounding for rational operations and exact external accumulators. -/
def quantize (G : Format) (mode : RoundingMode) (q : ℚ) (policy : Overflow := .checked) :
    Except Error (Number G) :=
  narrow G (G.roundedRaw mode q) policy

def neg (x : Number A) (G : Format) (mode : RoundingMode) (policy : Overflow := .checked) :
    Except Error (Number G) :=
  quantize G mode (-x.toRat) policy

def abs (x : Number A) (G : Format) (mode : RoundingMode) (policy : Overflow := .checked) :
    Except Error (Number G) :=
  quantize G mode |x.toRat| policy

def add (x : Number A) (y : Number B) (G : Format) (mode : RoundingMode)
    (policy : Overflow := .checked) : Except Error (Number G) :=
  quantize G mode (x.toRat + y.toRat) policy

def sub (x : Number A) (y : Number B) (G : Format) (mode : RoundingMode)
    (policy : Overflow := .checked) : Except Error (Number G) :=
  quantize G mode (x.toRat - y.toRat) policy

def mul (x : Number A) (y : Number B) (G : Format) (mode : RoundingMode)
    (policy : Overflow := .checked) : Except Error (Number G) :=
  quantize G mode (x.toRat * y.toRat) policy

/-- A zero divisor fails independently of the overflow policy. -/
def div (x : Number A) (y : Number B) (G : Format) (mode : RoundingMode)
    (policy : Overflow := .checked) : Except Error (Number G) :=
  if y.toRat = 0 then .error .divisionByZero else quantize G mode (x.toRat / y.toRat) policy

def recip (x : Number A) (G : Format) (mode : RoundingMode) (policy : Overflow := .checked) :
    Except Error (Number G) :=
  if x.toRat = 0 then .error .divisionByZero else quantize G mode x.toRat⁻¹ policy

/-- The product is neither rounded nor narrowed before adding the third operand. -/
def fma (x : Number A) (y : Number B) (z : Number C) (G : Format) (mode : RoundingMode)
    (policy : Overflow := .checked) : Except Error (Number G) :=
  quantize G mode (x.toRat * y.toRat + z.toRat) policy

/-- Accumulate at the exact product scale in an unbounded signed integer. -/
def dotRaw (xs : List (Number A × Number B)) : Int :=
  (xs.map fun p => p.1.raw * p.2.raw).sum

def dot (xs : List (Number A × Number B)) (G : Format) (mode : RoundingMode)
    (policy : Overflow := .checked) : Except Error (Number G) :=
  quantize G mode (dotRaw xs * (A.step * B.step)) policy

/-- Round to an unbounded integer, independently of any storage policy. -/
def roundInt (x : Number A) (mode : RoundingMode) : Int :=
  Ieee754.FlagSpec.roundInt mode x.toRat

/-- Encode that integer exactly on the destination grid before narrowing. -/
def integral (x : Number A) (G : Format) (mode : RoundingMode) (policy : Overflow := .checked) :
    Except Error (Number G) :=
  narrow G (x.roundInt mode * 2 ^ G.fracBits) policy

/-- Scale a nonnegative radicand by the inverse square of the destination step. -/
def sqrtRaw (G : Format) (mode : RoundingMode) (q : ℚ) : Int :=
  Ieee754.FlagSpec.roundIntSqrt mode (q / 2 ^ (2 * -(G.fracBits : ℤ)))

def sqrt (x : Number A) (G : Format) (mode : RoundingMode) (policy : Overflow := .checked) :
    Except Error (Number G) :=
  if x.toRat < 0 then .error .negativeSqrt else narrow G (sqrtRaw G mode x.toRat) policy

/-- Compare values across formats without rounding either operand. -/
def compareValue (x : Number A) (y : Number B) : Ordering :=
  compare x.toRat y.toRat

end Number
end Silmaril.Numeric.FixedPoint
