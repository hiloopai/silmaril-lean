module

public import Silmaril.Numeric.Timestamp.Defs

/-! # Checked fixed durations with rational tick periods -/

@[expose] public section

namespace Silmaril.Numeric.Duration.Fixed

open Timestamp (TickUnit Ticks Kind ConversionError)

/-- The length of one tick in nanoseconds, given by a positive ratio. -/
structure Period where
  numerator : Int
  denominator : Int
  numerator_pos : 0 < numerator
  denominator_pos : 0 < denominator

def Period.ofUnit (unit : TickUnit) : Period :=
  ⟨unit.nanosecondsPerTick, 1, by cases unit <;> decide, by decide⟩

inductive Sign where
  | signed
  | nonnegative
  deriving DecidableEq, Repr

/-- Inclusive bounds on the stored tick count. -/
structure Bounds where
  lower : Int
  upper : Int
  ordered : lower ≤ upper

structure Representation where
  sign : Sign
  bounds : Option Bounds

def Representation.Fits (repr : Representation) (ticks : Int) : Prop :=
  (repr.sign = .nonnegative → 0 ≤ ticks) ∧
    match repr.bounds with
    | none => True
    | some bounds => bounds.lower ≤ ticks ∧ ticks ≤ bounds.upper

instance (repr : Representation) (ticks : Int) : Decidable (repr.Fits ticks) := by
  unfold Representation.Fits
  cases repr.bounds <;> infer_instance

def Representation.unbounded (sign : Sign) : Representation := ⟨sign, none⟩

def Representation.int64 : Representation :=
  ⟨.signed, some ⟨Int64.minValue.toInt, Int64.maxValue.toInt, by decide⟩⟩

inductive Rounding where
  | exact
  | floor
  | ceiling
  | towardZero
  deriving DecidableEq, Repr

/-- Round a ratio with positive denominator. Exact conversion refuses fractional ticks. -/
def Rounding.round (mode : Rounding) (numerator denominator : Int)
    (_ : 0 < denominator) : Option Int :=
  match mode with
  | .exact => if numerator % denominator = 0 then some (numerator / denominator) else none
  | .floor => some (numerator / denominator)
  | .ceiling => some (numerator / denominator + if numerator % denominator = 0 then 0 else 1)
  | .towardZero => some (numerator.tdiv denominator)

structure Value (period : Period) (repr : Representation) where
  ticks : Int
  fits : repr.Fits ticks
  deriving DecidableEq, Repr

/-- Check an already integral tick count. Sign and range apply to the stored count. -/
def ofTicks (period : Period) (repr : Representation) (ticks : Int) :
    Except ConversionError (Value period repr) :=
  if h : repr.Fits ticks then .ok ⟨ticks, h⟩ else .error .outOfRange

/-- Quantize a ratio of destination ticks, checking precision before representability. -/
def quantize (target : Period) (repr : Representation) (mode : Rounding)
    (numerator denominator : Int) (positive : 0 < denominator) :
    Except ConversionError (Value target repr) :=
  match mode.round numerator denominator positive with
  | none => .error .precisionLoss
  | some ticks => ofTicks target repr ticks

namespace Value

variable {period other : Period} {repr otherRepr : Representation}

/-- The rational nanosecond denotation has this numerator and the period's denominator. -/
def scaled (value : Value period repr) : Int := value.ticks * period.numerator

/-- Equality of rational nanosecond denotations by cross multiplication. -/
def SameDuration (value : Value period repr) (result : Value other otherRepr) : Prop :=
  value.scaled * other.denominator = result.scaled * period.denominator

def convert (value : Value period repr) (target : Period) (targetRepr : Representation)
    (mode : Rounding) : Except ConversionError (Value target targetRepr) :=
  quantize target targetRepr mode (value.scaled * target.denominator)
    (period.denominator * target.numerator) (Int.mul_pos period.denominator_pos target.numerator_pos)

/-- Add durations with possibly different periods and round the sum once in the target unit. -/
def compose (left : Value period repr) (right : Value other otherRepr)
    (target : Period) (targetRepr : Representation) (mode : Rounding) :
    Except ConversionError (Value target targetRepr) :=
  quantize target targetRepr mode
    ((left.scaled * other.denominator + right.scaled * period.denominator) * target.denominator)
    (period.denominator * other.denominator * target.numerator)
    (Int.mul_pos (Int.mul_pos period.denominator_pos other.denominator_pos) target.numerator_pos)

/-- Same-period addition checks the final count without a rescaling step. -/
def add (left : Value period repr) (right : Value period repr) :
    Except ConversionError (Value period repr) :=
  ofTicks period repr (left.ticks + right.ticks)

end Value

/-- End minus start on a shared timestamp coordinate, rounded once into the destination.
    The timestamp kind fixes the epoch and the meaning of the difference. -/
def between {kind : Kind} {startUnit endUnit : TickUnit} (start : Ticks kind startUnit)
    (stop : Ticks kind endUnit) (period : Period) (repr : Representation) (mode : Rounding) :
    Except ConversionError (Value period repr) :=
  quantize period repr mode ((stop.denote.ticks - start.denote.ticks) * period.denominator)
    period.numerator period.numerator_pos

end Silmaril.Numeric.Duration.Fixed
