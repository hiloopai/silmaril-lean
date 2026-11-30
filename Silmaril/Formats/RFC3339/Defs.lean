module

public import Silmaril.Numeric.DecimalText
public import Silmaril.Numeric.Gregorian.Defs

/-! # RFC 3339 date-time text

The bare grammar accepts either ASCII case of T and Z. Parsing checks the
calendar and field ranges and preserves second 60 pending UTC leap validation.
The offset interpretation follows RFC 3339 (July 2002) §4.3.
-/

@[expose] public section

namespace Silmaril.Formats.RFC3339

open Numeric.Gregorian (CivilDate daysInMonth)

/-- The digits following the decimal point, with their full precision. -/
structure Fraction where
  digits : List Char
  nonempty : digits ≠ []
  decimal : digits.all Char.isDigit = true
  deriving DecidableEq, Repr

/-- The fractional second is exactly `coefficient / 10 ^ digits.length`. -/
def Fraction.coefficient (value : Fraction) : Nat := Numeric.DecimalText.digitsValue value.digits

def Fraction.ofDigits? (digits : List Char) : Option Fraction :=
  if h : digits ≠ [] ∧ digits.all Char.isDigit = true then some ⟨digits, h.1, h.2⟩ else none

/-- RFC 3339 §4.3 as published in July 2002. `ahead 0` is the spelling
`+00:00`. With `unknownLocal` (`-00:00`), the fields already give UTC
and the offset to local time is unknown. -/
inductive Offset where
  | z
  | ahead (minutes : Fin 1440)
  | behind (minutes : Fin 1440) (nonzero : 0 < minutes.val)
  | unknownLocal
  deriving DecidableEq, Repr

/-- Minutes to subtract from the displayed minute to obtain the UTC minute.
The zero shift for `unknownLocal` describes the UTC reading in the text. -/
def Offset.utcShiftMinutes : Offset → Int
  | .z | .unknownLocal => 0
  | .ahead value => value.val
  | .behind value _ => -(value.val : Int)

/-- Gregorian date and bounded clock fields with their supplied offset.
The optional fraction distinguishes an absent fraction from an explicit zero. -/
structure DateTime where
  date : CivilDate
  validDate : date.Valid
  fourDigitYear : 0 ≤ date.year ∧ date.year < 10000
  hour : Fin 24
  minute : Fin 60
  second : Fin 61
  fraction : Option Fraction
  offset : Offset
  deriving DecidableEq, Repr

/-- Signed UTC minute label relative to 1970-01-01T00:00Z.
This coordinate retains the minute containing second 60 and counts labels
without applying any leap adjustments. -/
def DateTime.utcMinute (value : DateTime) : Int :=
  let day := value.date.toEpochDay?.get (by simp [CivilDate.toEpochDay?, value.validDate])
  day * 1440 + (value.hour.val : Int) * 60 + value.minute.val -
    value.offset.utcShiftMinutes

def DateTime.utcEpochDay (value : DateTime) : Int := value.utcMinute / 1440

/-- Leap adjustment at the end of a UTC month. -/
inductive LeapAdjustment where
  | ordinary
  | insertion
  | deletion
  deriving DecidableEq, Repr

def LeapAdjustment.lastSecond : LeapAdjustment → Nat
  | .ordinary => 59
  | .insertion => 60
  | .deletion => 58

/-- The caller supplies a decision for the last minute of the given UTC
epoch day. `none` means the policy has no coverage for that day. -/
abbrev LeapPolicy := Int → Option LeapAdjustment

inductive LeapError where
  | uncovered
  | invalidSecond
  deriving DecidableEq, Repr

def DateTime.isUtcMonthEnd (value : DateTime) : Bool :=
  let date := CivilDate.ofEpochDay value.utcEpochDay
  value.utcMinute % 1440 == 1439 && date.day == daysInMonth date.year date.month

/-- Check RFC 3339 §5.7 after shifting the minute to UTC. The policy is only
needed for seconds 59 and 60 in the final UTC minute of a month. -/
def DateTime.validateLeap (value : DateTime) (policy : LeapPolicy) : Except LeapError Unit :=
  if 59 ≤ value.second.val ∧ value.isUtcMonthEnd = true then
    match policy value.utcEpochDay with
    | none => .error .uncovered
    | some adjustment =>
      if value.second.val ≤ adjustment.lastSecond then .ok () else .error .invalidSecond
  else if value.second.val ≤ 59 then .ok ()
  else .error .invalidSecond

inductive Error where
  | syntax
  | invalidDate
  | invalidTime
  | invalidOffset
  deriving DecidableEq, Repr

namespace Internal

def parseDigits (digits : List Char) : Except Error Nat :=
  match Numeric.DecimalText.parseNat digits with
  | none => .error .syntax
  | some n => .ok n

def parseOffset : List Char → Except Error Offset
  | ['Z'] | ['z'] => .ok .z
  | [sign, h₁, h₂, ':', m₁, m₂] =>
    if sign != '+' && sign != '-' then .error .syntax
    else do
      let hour ← parseDigits [h₁, h₂]
      let minute ← parseDigits [m₁, m₂]
      if h : hour < 24 ∧ minute < 60 then
        let total : Fin 1440 := ⟨hour * 60 + minute, by omega⟩
        if sign == '+' then .ok (.ahead total)
        else if nonzero : 0 < total.val then .ok (.behind total nonzero)
        else .ok .unknownLocal
      else .error .invalidOffset
  | _ => .error .syntax

def parseSuffix : List Char → Except Error (Option Fraction × Offset)
  | '.' :: rest => do
    let (digits, zone) := rest.span Char.isDigit
    let some fraction := Fraction.ofDigits? digits | throw .syntax
    let offset ← parseOffset zone
    return (some fraction, offset)
  | zone => do
    let offset ← parseOffset zone
    return (none, offset)

def parseChars : List Char → Except Error DateTime
  | y₁ :: y₂ :: y₃ :: y₄ :: '-' :: m₁ :: m₂ :: '-' :: d₁ :: d₂ :: sep ::
      h₁ :: h₂ :: ':' :: i₁ :: i₂ :: ':' :: s₁ :: s₂ :: suffix =>
    if sep != 'T' && sep != 't' then .error .syntax
    else do
      let year ← parseDigits [y₁, y₂, y₃, y₄]
      let month ← parseDigits [m₁, m₂]
      let day ← parseDigits [d₁, d₂]
      let hour ← parseDigits [h₁, h₂]
      let minute ← parseDigits [i₁, i₂]
      let second ← parseDigits [s₁, s₂]
      let (fraction, offset) ← parseSuffix suffix
      let date : CivilDate := ⟨year, month, day⟩
      if valid : date.Valid ∧ (0 ≤ date.year ∧ date.year < 10000) then
        if clock : hour < 24 ∧ minute < 60 ∧ second < 61 then
          .ok ⟨date, valid.1, valid.2, ⟨hour, clock.1⟩, ⟨minute, clock.2.1⟩,
            ⟨second, clock.2.2⟩, fraction, offset⟩
        else .error .invalidTime
      else .error .invalidDate
  | _ => .error .syntax

end Internal

/-- Consume an entire RFC 3339 §5.6 date-time string. Use
`DateTime.validateLeap` to apply the UTC leap-second restrictions in §5.7. -/
def parse (input : String) : Except Error DateTime := Internal.parseChars input.toList

/-- The uppercase profile required by RFC 4287 §3.3 and CBOR tag 0
(RFC 8949 §3.4.1). Leap validation is shared with the base parser. -/
def parseUppercase (input : String) : Except Error DateTime :=
  let chars := input.toList
  if 't' ∈ chars ∨ 'z' ∈ chars then .error .syntax
  else Internal.parseChars chars

end Silmaril.Formats.RFC3339
