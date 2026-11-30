module

public import Silmaril.Numeric.DecimalText
public import Silmaril.Numeric.Gregorian.Month.Defs
public import Silmaril.Numeric.Timestamp.Defs

/-! # W3C Date and Time Formats

Wolf and Wicksteed, W3C Note of 27 August 1998,
<https://www.w3.org/TR/1998/NOTE-datetime-19980827>.
-/

@[expose] public section

namespace Silmaril.Formats.W3CDateTime

open Numeric.DecimalText (digitsValue)
open Numeric.Gregorian (CivilDate CivilMonth)

/-- The fixed-width fields retain their written characters. The grammar checks
that each character is an ASCII decimal digit. -/
structure Field2 where
  first : Char
  last : Char
  deriving DecidableEq, Repr

structure Field4 where
  first : Char
  second : Char
  third : Char
  last : Char
  deriving DecidableEq, Repr

def Field2.chars (field : Field2) : List Char := [field.first, field.last]
def Field4.chars (field : Field4) : List Char := [field.first, field.second, field.third, field.last]
def Field2.number (field : Field2) : Nat := digitsValue field.chars
def Field4.number (field : Field4) : Nat := digitsValue field.chars

structure MonthFields where
  year : Field4
  month : Field2
  deriving DecidableEq, Repr

structure DateFields where
  month : MonthFields
  day : Field2
  deriving DecidableEq, Repr

structure MinuteFields where
  hour : Field2
  minute : Field2
  deriving DecidableEq, Repr

def MonthFields.civil (fields : MonthFields) : CivilMonth := ⟨fields.year.number, fields.month.number⟩
def DateFields.civil (fields : DateFields) : CivilDate :=
  ⟨fields.month.year.number, fields.month.month.number, fields.day.number⟩

/-- The two numeric signs and Z are preserved even for zero. -/
inductive Zone where
  | z
  | ahead (offset : MinuteFields)
  | behind (offset : MinuteFields)
  deriving DecidableEq, Repr

/-- An empty digit list is excluded by the grammar. -/
inductive Seconds where
  | omitted
  | whole (second : Field2)
  | fraction (second : Field2) (digits : List Char)
  deriving DecidableEq, Repr

inductive Precision where
  | year | month | date | minute | second | fraction
  deriving DecidableEq, Repr

inductive Value where
  | year (year : Field4)
  | month (month : MonthFields)
  | date (date : DateFields)
  | timed (date : DateFields) (time : MinuteFields) (seconds : Seconds) (zone : Zone)
  deriving DecidableEq, Repr

def Value.precision : Value → Precision
  | .year _ => .year
  | .month _ => .month
  | .date _ => .date
  | .timed _ _ .omitted _ => .minute
  | .timed _ _ (.whole _) _ => .second
  | .timed _ _ (.fraction ..) _ => .fraction

def Seconds.digits : Seconds → List Char
  | .fraction _ digits => digits
  | _ => []

def Value.fractionWidth : Value → Nat
  | .timed _ _ seconds _ => seconds.digits.length
  | _ => 0

/-- An adopting specification chooses lower and upper digit counts independently
of the one-or-more syntax. A missing upper bound means unlimited. -/
structure FractionPolicy where
  minDigits : Nat := 1
  minPositive : 0 < minDigits := by decide
  maxDigits : Option Nat := none
  maxAtLeastMin : ∀ max ∈ maxDigits, minDigits ≤ max := by simp

/-- The choices for an adopting specification. The all-forms context admits all
six shapes, both TZD forms and every positive fractional width. -/
structure Context where
  precision : Precision → Bool := fun _ => true
  fraction : FractionPolicy := {}
  utcDesignator : Bool := true
  numericOffset : Bool := true

def Context.all : Context := {}

def Context.allows (context : Context) (value : Value) : Bool :=
  context.precision value.precision &&
    (match value with
      | .timed _ _ _ .z => context.utcDesignator
      | .timed _ _ _ _ => context.numericOffset
      | _ => true) &&
    (match value with
      | .timed _ _ (.fraction _ digits) _ =>
        decide (context.fraction.minDigits ≤ digits.length) &&
          (context.fraction.maxDigits.all fun max => decide (digits.length ≤ max))
      | _ => true)

namespace Internal

def monthChars (fields : MonthFields) : List Char := fields.year.chars ++ '-' :: fields.month.chars
def dateChars (fields : DateFields) : List Char := monthChars fields.month ++ '-' :: fields.day.chars
def minuteChars (fields : MinuteFields) : List Char := fields.hour.chars ++ ':' :: fields.minute.chars

def zoneChars : Zone → List Char
  | .z => ['Z']
  | .ahead offset => '+' :: minuteChars offset
  | .behind offset => '-' :: minuteChars offset

def secondChars : Seconds → List Char
  | .omitted => []
  | .whole second => ':' :: second.chars
  | .fraction second digits => ':' :: (second.chars ++ '.' :: digits)

def chars : Value → List Char
  | .year year => year.chars
  | .month month => monthChars month
  | .date date => dateChars date
  | .timed fields time seconds zone =>
    dateChars fields ++ 'T' :: (minuteChars time ++ secondChars seconds ++ zoneChars zone)

def monthDigits (fields : MonthFields) : List (List Char) := [fields.year.chars, fields.month.chars]
def dateDigits (fields : DateFields) : List (List Char) := monthDigits fields.month ++ [fields.day.chars]
def minuteDigits (fields : MinuteFields) : List (List Char) := [fields.hour.chars, fields.minute.chars]

def secondDigits : Seconds → List (List Char)
  | .omitted => []
  | .whole second => [second.chars]
  | .fraction second digits => [second.chars, digits]

def zoneDigits : Zone → List (List Char)
  | .z => []
  | .ahead offset | .behind offset => minuteDigits offset

def digitFields : Value → List (List Char)
  | .year year => [year.chars]
  | .month month => monthDigits month
  | .date date => dateDigits date
  | .timed date time seconds zone => dateDigits date ++ minuteDigits time ++
      secondDigits seconds ++ zoneDigits zone

end Internal

/-- Each digit field is nonempty and contains only ASCII decimal digits.
Fixed widths are given by Field2 and Field4. -/
def Value.Digits (value : Value) : Prop :=
  ∀ digits ∈ Internal.digitFields value, digits ≠ [] ∧ digits.all Char.isDigit = true

instance (value : Value) : Decidable value.Digits :=
  inferInstanceAs (Decidable (∀ digits ∈ Internal.digitFields value,
    digits ≠ [] ∧ digits.all Char.isDigit = true))

/-- The six layouts specified by the Note, consuming the entire input. -/
def Spells (input : String) (value : Value) : Prop :=
  input.toList = Internal.chars value ∧ value.Digits

def MinuteFields.Valid (fields : MinuteFields) : Prop := fields.hour.number < 24 ∧ fields.minute.number < 60

instance (fields : MinuteFields) : Decidable fields.Valid :=
  inferInstanceAs (Decidable (fields.hour.number < 24 ∧ fields.minute.number < 60))

def Zone.Valid : Zone → Prop
  | .z => True
  | .ahead offset | .behind offset => offset.Valid

instance (zone : Zone) : Decidable zone.Valid := by cases zone <;> unfold Zone.Valid <;> infer_instance

def Seconds.Valid : Seconds → Prop
  | .omitted => True
  | .whole second | .fraction second _ => second.number < 60

instance (seconds : Seconds) : Decidable seconds.Valid := by
  cases seconds <;> unfold Seconds.Valid <;> infer_instance

/-- Value range checks after recognizing the layout. Years use the repository's
proleptic Gregorian numbering. Numeric offsets use the Note's hh:mm ranges. -/
def Value.Valid : Value → Prop
  | .year _ => True
  | .month fields => fields.civil.Valid
  | .date fields => fields.civil.Valid
  | .timed fields time seconds zone => fields.civil.Valid ∧ time.Valid ∧ seconds.Valid ∧ zone.Valid

instance (value : Value) : Decidable value.Valid := by
  cases value <;> unfold Value.Valid <;> infer_instance

/-- Declarative admission combines grammar, field semantics and adopter policy. -/
def Admits (context : Context) (input : String) (value : Value) : Prop :=
  Spells input value ∧ value.Valid ∧ context.allows value = true

namespace Internal

def scanZone : List Char → Option Zone
  | ['Z'] => some .z
  | ['+', h₁, h₂, ':', m₁, m₂] => some (.ahead ⟨⟨h₁, h₂⟩, ⟨m₁, m₂⟩⟩)
  | ['-', h₁, h₂, ':', m₁, m₂] => some (.behind ⟨⟨h₁, h₂⟩, ⟨m₁, m₂⟩⟩)
  | _ => none

def scanSeconds : List Char → Option (Seconds × Zone)
  | ':' :: s₁ :: s₂ :: '.' :: rest =>
    let (digits, suffix) := rest.span Char.isDigit
    (scanZone suffix).map fun zone => (.fraction ⟨s₁, s₂⟩ digits, zone)
  | ':' :: s₁ :: s₂ :: suffix => (scanZone suffix).map fun zone => (.whole ⟨s₁, s₂⟩, zone)
  | suffix => (scanZone suffix).map fun zone => (.omitted, zone)

def scan : List Char → Option Value
  | [y₁, y₂, y₃, y₄] => some (.year ⟨y₁, y₂, y₃, y₄⟩)
  | [y₁, y₂, y₃, y₄, '-', m₁, m₂] => some (.month ⟨⟨y₁, y₂, y₃, y₄⟩, ⟨m₁, m₂⟩⟩)
  | y₁ :: y₂ :: y₃ :: y₄ :: '-' :: m₁ :: m₂ :: '-' :: d₁ :: d₂ :: rest =>
    let date : DateFields := ⟨⟨⟨y₁, y₂, y₃, y₄⟩, ⟨m₁, m₂⟩⟩, ⟨d₁, d₂⟩⟩
    match rest with
    | [] => some (.date date)
    | 'T' :: h₁ :: h₂ :: ':' :: i₁ :: i₂ :: suffix =>
      (scanSeconds suffix).map fun (seconds, zone) => .timed date ⟨⟨h₁, h₂⟩, ⟨i₁, i₂⟩⟩ seconds zone
    | _ => none
  | _ => none

def checked (context : Context) (value : Value) : Bool :=
  decide value.Digits && decide value.Valid && context.allows value

end Internal

/-- Parse the entire profile text under the supplied adoption policy. -/
def parse? (context : Context) (input : String) : Option Value :=
  (Internal.scan input.toList).filter (Internal.checked context)

/-- Render a source value with its exact spelling, including zero signs and
fractional zeros. A manually constructed value must satisfy the same checks as
parsed text. -/
def render? (context : Context) (value : Value) : Option String :=
  if Internal.checked context value then some (String.ofList (Internal.chars value)) else none

open Numeric.Gregorian (MonthInterval yearStart)
open Numeric.Timestamp (TickUnit Ticks)

/-- Signed minutes added to UTC to obtain local time. The two numeric signs
applied to zero give the same offset. -/
def Zone.minutes : Zone → Int
  | .z => 0
  | .ahead offset => (offset.hour.number : Int) * 60 + offset.minute.number
  | .behind offset => -((offset.hour.number : Int) * 60 + offset.minute.number)

/-- An exact nominal UTC coordinate in seconds relative to 1970-01-01.
The decimal coefficient and width describe the nonnegative part added to
the signed whole-second count. -/
structure ExactInstant where
  wholeSeconds : Int
  coefficient : Nat
  places : Nat
  deriving DecidableEq, Repr

def ExactInstant.denominator (value : ExactInstant) : Int := 10 ^ value.places

def ExactInstant.numerator (value : ExactInstant) : Int :=
  value.wholeSeconds * value.denominator + value.coefficient

def ExactInstant.seconds (value : ExactInstant) : ℚ :=
  (value.numerator : ℚ) / (value.denominator : ℚ)

/-- Civil spans use signed epoch days. Minutes use half-open nominal UTC
spans of 60 seconds. Seconds and fractions give exact nominal UTC points. -/
inductive Observation where
  | civil (interval : MonthInterval)
  | minute (startSeconds : Int)
  | instant (value : ExactInstant)
  deriving DecidableEq, Repr

inductive ProjectionError where
  | invalidValue
  | missingOffset
  | missingSecond
  | precisionLoss
  deriving DecidableEq, Repr

namespace Internal

def utcMinuteStart (day : Int) (time : MinuteFields) (zone : Zone) : Int :=
  day * 86400 + (time.hour.number : Int) * 3600 + (time.minute.number : Int) * 60 - zone.minutes * 60

def observeTimed (day : Int) (time : MinuteFields) (seconds : Seconds) (zone : Zone) : Observation :=
  let start := utcMinuteStart day time zone
  match seconds with
  | .omitted => .minute start
  | .whole second => .instant ⟨start + second.number, 0, 0⟩
  | .fraction second digits => .instant ⟨start + second.number, digitsValue digits, digits.length⟩

end Internal

/-- Interpret a valid source value without supplying missing fields or using
the machine's time zone. The exclusive end of a civil span can lie outside
the four-digit wire range. -/
def Value.observe (value : Value) : Except ProjectionError Observation :=
  if value.Digits ∧ value.Valid then
    match value with
    | .year field => .ok (.civil ⟨yearStart field.number, yearStart ((field.number : Int) + 1)⟩)
    | .month fields =>
      fields.civil.interval?.elim (.error .invalidValue) (fun bounds => .ok (.civil bounds))
    | .date fields =>
      fields.civil.toEpochDay?.elim (.error .invalidValue) (fun day => .ok (.civil ⟨day, day + 1⟩))
    | .timed fields time seconds zone =>
      fields.civil.toEpochDay?.elim (.error .invalidValue)
        (fun day => .ok (Internal.observeTimed day time seconds zone))
  else .error .invalidValue

/-- Get a point only when the text supplies seconds and an explicit offset. -/
def Value.toExactInstant (value : Value) : Except ProjectionError ExactInstant := do
  match ← value.observe with
  | .civil _ => .error .missingOffset
  | .minute _ => .error .missingSecond
  | .instant instant => .ok instant

/-- Encode an exact point on the requested tick grid. Excess written decimal
places are allowed when the value lies on that grid. -/
def ExactInstant.toTicks (value : ExactInstant) (unit : TickUnit) :
    Except ProjectionError (Ticks .utcInstant unit) :=
  let numerator := value.numerator * 1000000000
  let denominator := value.denominator * unit.nanosecondsPerTick
  if numerator % denominator = 0 then .ok ⟨numerator / denominator⟩
  else .error .precisionLoss

/-- Convert a complete reading to exact ticks, preserving failure by stage. -/
def Value.toUtcTicks (value : Value) (unit : TickUnit) :
    Except ProjectionError (Ticks .utcInstant unit) := do
  let instant ← value.toExactInstant
  instant.toTicks unit

/-- The application can require equal written resolution or compare extents
of different resolutions on their common axis. -/
inductive ComparisonPolicy where
  | samePrecision
  | byExtent
  deriving DecidableEq, Repr

inductive Comparison where
  | before | after | same | overlaps
  deriving DecidableEq, Repr

namespace Internal

inductive Extent where
  | point (start : ℚ)
  | interval (start stop : ℚ)
  deriving DecidableEq

def Extent.lower : Extent → ℚ
  | .point start | .interval start _ => start

def Extent.before (left right : Extent) : Bool :=
  match left with
  | .point start => decide (start < right.lower)
  | .interval _ stop => decide (stop ≤ right.lower)

def Extent.compare (left right : Extent) : Comparison :=
  if left = right then .same
  else if left.before right then .before
  else if right.before left then .after
  else .overlaps

def extent : Observation → Extent
  | .civil interval => .interval interval.start interval.stop
  | .minute start => .interval start ((start : ℚ) + 60)
  | .instant instant => .point instant.seconds

def isCivil : Observation → Bool
  | .civil _ => true
  | _ => false

end Internal

/-- Date-only values and explicit-offset values have different axes. With
equal-resolution comparison, differing fraction widths are also incomparable. -/
def compare? (policy : ComparisonPolicy) (left right : Value) : Option Comparison := do
  if policy = .samePrecision &&
      (left.precision ≠ right.precision ∨ left.fractionWidth ≠ right.fractionWidth) then none
  else
    let lhs ← left.observe.toOption
    let rhs ← right.observe.toOption
    if Internal.isCivil lhs = Internal.isCivil rhs then
      some ((Internal.extent lhs).compare (Internal.extent rhs))
    else none

end Silmaril.Formats.W3CDateTime
