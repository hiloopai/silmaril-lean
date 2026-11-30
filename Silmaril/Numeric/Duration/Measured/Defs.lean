module

public import Silmaril.Numeric.Duration.Fixed.Defs

/-! # Elapsed readings and uncertainty at a shared clock origin -/

@[expose] public section

namespace Silmaril.Numeric.Duration.Measured

open Fixed (Period)

/-- The caller identifies the concrete source instance. The coordinate period
    and the source's reported resolution are separate quantities. -/
structure Clock where
  source : String
  instanceId : Nat
  period : Period
  resolution : Period

/-- The caller identifies the epoch or reset of this source instance. -/
structure Origin (clock : Clock) where
  id : Nat

/-- Inclusive integer bounds in the clock's coordinate ticks. -/
structure Interval (clock : Clock) (origin : Origin clock) where
  lower : Int
  upper : Int
  ordered : lower ≤ upper
  deriving DecidableEq, Repr

namespace Interval

variable {clock : Clock} {origin : Origin clock}

def Contains (range : Interval clock origin) (ticks : Int) : Prop :=
  range.lower ≤ ticks ∧ ticks ≤ range.upper

instance (range : Interval clock origin) (ticks : Int) : Decidable (range.Contains ticks) :=
  inferInstanceAs (Decidable (_ ∧ _))

def Within (inner outer : Interval clock origin) : Prop :=
  outer.lower ≤ inner.lower ∧ inner.upper ≤ outer.upper

def add (left right : Interval clock origin) : Interval clock origin :=
  ⟨left.lower + right.lower, left.upper + right.upper,
    Int.add_le_add left.ordered right.ordered⟩

/-- Every difference of a stop and a start lies in this interval. -/
def subtract (stop start : Interval clock origin) : Interval clock origin :=
  ⟨stop.lower - start.upper, stop.upper - start.lower,
    Int.sub_le_sub stop.ordered start.ordered⟩

end Interval

/-- A reported count and caller-supplied accuracy allowances in coordinate ticks.
    The accuracy contract is conditional on containment of the underlying count. -/
structure Reading (clock : Clock) (origin : Origin clock) where
  ticks : Int
  errorBelow : Nat
  errorAbove : Nat

namespace Reading

variable {clock : Clock} {origin : Origin clock}

def possible (reading : Reading clock origin) : Interval clock origin :=
  ⟨reading.ticks - reading.errorBelow, reading.ticks + reading.errorAbove, by omega⟩

/-- Subtract only readings from the same concrete source and origin. -/
def elapsed (start stop : Reading clock origin) : Interval clock origin :=
  stop.possible.subtract start.possible

/-- Report the difference of the central counts using the requested fixed conversion.
    The uncertainty remains available through `elapsed`. -/
def reportElapsed (start stop : Reading clock origin) (target : Period)
    (repr : Fixed.Representation) (mode : Fixed.Rounding) :
    Except Timestamp.ConversionError (Fixed.Value target repr) :=
  Fixed.quantize target repr mode
    ((stop.ticks - start.ticks) * clock.period.numerator * target.denominator)
    (clock.period.denominator * target.numerator)
    (Int.mul_pos clock.period.denominator_pos target.numerator_pos)

end Reading

end Silmaril.Numeric.Duration.Measured
