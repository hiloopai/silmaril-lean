module

public import Mathlib.Data.Nat.Log
public import Silmaril.Numeric.Gregorian.Defs
public import Silmaril.Numeric.Timestamp.Defs

/-! # Amazon Ion timestamp values

The semantic fields are UTC fields. An offset records the displacement from
UTC to the original local time. See `docs/projects/numerics/ion-timestamp.md`.
-/

@[expose] public section

namespace Silmaril.Formats.IonTimestamp

open Numeric.Gregorian (CivilDate)
open Numeric.Timestamp (Ticks)

/-- Unknown local offset still supplies UTC clock fields under Ion's RFC 3339 convention. -/
inductive Offset where
  | unknown
  | known (minutes : Int)
  deriving DecidableEq, Repr

def Offset.shift : Offset → Int
  | .unknown => 0
  | .known minutes => minutes

/-- The exact digit string is recovered by zero-padding the coefficient to the scale. -/
structure Fraction where
  coefficient : Nat
  scale : Nat
  deriving DecidableEq, Repr

/-- For positive scale this is the decimal condition `coefficient < 10^scale`.
Using the digit count avoids constructing a power of ten from an untrusted wire exponent. -/
def Fraction.Valid (f : Fraction) : Prop :=
  Nat.log 10 f.coefficient < f.scale

instance (f : Fraction) : Decidable f.Valid :=
  inferInstanceAs (Decidable (_ < _))

structure Day where
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

structure Minute where
  date : Day
  hour : Nat
  minute : Nat
  offset : Offset
  deriving DecidableEq, Repr

/-- The constructor determines exactly which fields are present. -/
inductive Detail where
  | year
  | month (month : Nat)
  | day (date : Day)
  | minute (time : Minute)
  | second (time : Minute) (second : Nat)
  | fraction (time : Minute) (second : Nat) (fraction : Fraction)
  deriving DecidableEq, Repr

inductive Precision where
  | year | month | day | minute | second
  | fraction (scale : Nat)
  deriving DecidableEq, Repr

def Detail.precision : Detail → Precision
  | .year => .year
  | .month _ => .month
  | .day _ => .day
  | .minute _ => .minute
  | .second _ _ => .second
  | .fraction _ _ f => .fraction f.scale

def Detail.time? : Detail → Option Minute
  | .minute time | .second time _ | .fraction time _ _ => some time
  | _ => none

def Detail.offset (detail : Detail) : Offset :=
  (detail.time?.map Minute.offset).getD .unknown

def Detail.secondOfMinute : Detail → Nat
  | .second _ seconds | .fraction _ seconds _ => seconds
  | _ => 0

def Detail.fraction? : Detail → Option Fraction
  | .fraction _ _ f => some f
  | _ => none

/-- Fields common to wire representations, with numeric bounds still unchecked. -/
structure Fields where
  year : Int
  detail : Detail
  deriving DecidableEq, Repr

/-- Ion defaults omitted date fields to January and the first day for instant interpretation. -/
def Fields.date (fields : Fields) : CivilDate :=
  let date : Day := match fields.detail with
    | .year => ⟨1, 1⟩
    | .month month => ⟨month, 1⟩
    | .day date => date
    | .minute time | .second time _ | .fraction time _ _ => time.date
  ⟨fields.year, date.month, date.day⟩

def Fields.minuteOfDay (fields : Fields) : Nat :=
  (fields.detail.time?.map fun time => 60 * time.hour + time.minute).getD 0

def Minute.Valid (time : Minute) : Prop :=
  time.hour < 24 ∧ time.minute < 60 ∧ -1440 < time.offset.shift ∧ time.offset.shift < 1440

instance (time : Minute) : Decidable time.Valid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def Detail.Valid : Detail → Prop
  | .year | .month _ | .day _ => True
  | .minute time => time.Valid
  | .second time seconds => time.Valid ∧ seconds < 60
  | .fraction time seconds frac => time.Valid ∧ seconds < 60 ∧ frac.Valid

instance (detail : Detail) : Decidable detail.Valid :=
  by cases detail <;> simp only [Detail.Valid] <;> infer_instance

def Fields.Valid (fields : Fields) : Prop :=
  1 ≤ fields.year ∧ fields.year ≤ 9999 ∧ fields.date.Valid ∧ fields.detail.Valid

instance (fields : Fields) : Decidable fields.Valid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def Fields.epochMinute? (fields : Fields) : Option Int :=
  fields.date.toEpochDay?.map fun day => day * 1440 + fields.minuteOfDay

namespace Internal

/-- Replace the date, hour and minute of a clock-bearing detail. -/
def placeClock (fields : Fields) (epochMinute : Int) : Fields :=
  let date := CivilDate.ofEpochDay (epochMinute / 1440)
  let within := (epochMinute % 1440).toNat
  let time : Minute :=
    ⟨⟨date.month, date.day⟩, within / 60, within % 60, fields.detail.offset⟩
  let detail := match fields.detail with
    | .second _ seconds => .second time seconds
    | .fraction _ seconds frac => .fraction time seconds frac
    | _ => .minute time
  ⟨date.year, detail⟩

end Internal

/-- Shift the clock while retaining the second, fraction, and original offset.
The displacement is in whole minutes. Date precisions have no clock to shift. -/
def Fields.shiftMinutes? (fields : Fields) (displacement : Int) : Option Fields :=
  if fields.detail.time?.isSome then
    fields.epochMinute?.map fun minute => Internal.placeClock fields (minute + displacement)
  else some fields

/-- Validated UTC fields plus the original offset and precision. -/
structure Timestamp where
  utc : Fields
  valid : utc.Valid
  deriving DecidableEq, Repr

def Timestamp.ofUTC? (utc : Fields) : Option Timestamp :=
  if h : utc.Valid then some ⟨utc, h⟩ else none

/-- Validate both the local fields and their normalized UTC fields. -/
def Timestamp.ofLocal? (localFields : Fields) : Option Timestamp := do
  let _ ← ofUTC? localFields
  let utc ← localFields.shiftMinutes? (-localFields.detail.offset.shift)
  ofUTC? utc

/-- Validation and normalization relation for local calendar fields. -/
def Timestamp.FromLocal (fields : Fields) (stamp : Timestamp) : Prop :=
  fields.Valid ∧ fields.shiftMinutes? (-fields.detail.offset.shift) = some stamp.utc

/-- Local field projection is conditional at the year boundaries of the text format. -/
def Timestamp.toLocal? (stamp : Timestamp) : Option Fields := do
  let fields ← stamp.utc.shiftMinutes? stamp.utc.detail.offset.shift
  if fields.Valid then some fields else none

inductive Value where
  | null
  | timestamp (stamp : Timestamp)
  deriving DecidableEq, Repr

/-- Ion equivalence retains precision and offset. UTC normalization eliminates
spelling differences such as `Z` and `+00:00`. -/
def Value.Equivalent (left right : Value) : Prop := left = right

/-- A nominal Unix instant in floor seconds and exact fractional digits. In this
projection, omitted seconds and fractions contribute zero. -/
structure Instant where
  seconds : Int
  fraction : Fraction
  deriving DecidableEq, Repr

def Timestamp.instant? (stamp : Timestamp) : Option Instant := do
  let minute ← stamp.utc.epochMinute?
  pure ⟨minute * 60 + stamp.utc.detail.secondOfMinute,
    stamp.utc.detail.fraction?.getD ⟨0, 0⟩⟩

/-- Compare decimal magnitudes without allocating space proportional to an
untrusted scale. Equal leading-digit positions bound the padding by the sizes
of the coefficients. -/
def Fraction.compareValue (left right : Fraction) : Ordering :=
  if left.coefficient = 0 ∨ right.coefficient = 0 then
    compare left.coefficient right.coefficient
  else
    let leading (f : Fraction) : Int := (Nat.log 10 f.coefficient : Int) - f.scale
    match compare (leading left) (leading right) with
    | .eq => compare (left.coefficient * 10 ^ (right.scale - left.scale))
        (right.coefficient * 10 ^ (left.scale - right.scale))
    | order => order

/-- Chronological comparison. The Ion specification defines value equivalence,
but leaves an order that breaks ties by offset or precision unspecified. -/
def Instant.compare (left right : Instant) : Ordering :=
  match Ord.compare left.seconds right.seconds with
  | .eq => left.fraction.compareValue right.fraction
  | order => order

/-- Exact projection to integer nanoseconds. Zero always fits. A scale that
exceeds the available digits cannot fit a nonzero coefficient. -/
def Fraction.nanoseconds? (f : Fraction) : Option Nat :=
  if f.coefficient = 0 then some 0
  else if f.scale ≤ 9 then some (f.coefficient * 10 ^ (9 - f.scale))
  else if Nat.log 10 f.coefficient < f.scale - 9 then none
  else
    let divisor := 10 ^ (f.scale - 9)
    if f.coefficient % divisor = 0 then some (f.coefficient / divisor) else none

/-- The bridge retains the original Ion value alongside its exact Unix coordinate.
Coarse precision and unknown offset are preserved as Ion metadata. -/
structure UnixProjection where
  source : Timestamp
  time : Ticks .utcInstant .nanosecond
  deriving DecidableEq, Repr

/-- Subnanosecond values without an exact integer representation yield `none`. -/
def Timestamp.toUnix? (stamp : Timestamp) : Option UnixProjection :=
  stamp.instant?.bind fun instant =>
    instant.fraction.nanoseconds?.map fun (nanos : Nat) =>
      ⟨stamp, ⟨instant.seconds * 1000000000 + (nanos : Int)⟩⟩

end Silmaril.Formats.IonTimestamp
