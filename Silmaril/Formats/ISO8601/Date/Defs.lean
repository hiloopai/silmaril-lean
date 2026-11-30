module

public import Silmaril.Formats.ISO8601.Defs
public import Silmaril.Numeric.Gregorian.ISODate.Defs

/-! # Four-digit basic and extended ordinal and ISO week dates -/

@[expose] public section

namespace Silmaril.Formats.ISO8601

open Numeric.Gregorian (OrdinalDate WeekDate)

/-- Separator style for a complete four-digit ordinal or week date. -/
inductive DateStyle where
  | basic
  | extended
  deriving DecidableEq, Repr

namespace Internal

/-- The fixed number of ASCII decimal places, most significant first. -/
def fixedDigits : Nat → Nat → List Char
  | 0, _ => []
  | width + 1, value =>
    (value / 10 ^ width).digitChar :: fixedDigits width (value % 10 ^ width)

def parseFixed? (width : Nat) (digits : List Char) : Option Nat :=
  if digits.length = width then Numeric.DecimalText.parseNat digits else none

def dash : DateStyle → List Char
  | .basic => []
  | .extended => ['-']

def stripPrefix? (literal chars : List Char) : Option (List Char) :=
  if chars.take literal.length = literal then some (chars.drop literal.length) else none

def ordinalChars (style : DateStyle) (value : OrdinalDate) : List Char :=
  fixedDigits 4 value.year.toNat ++ (dash style ++ fixedDigits 3 value.ordinal)

def weekChars (style : DateStyle) (value : WeekDate) : List Char :=
  fixedDigits 4 value.year.toNat ++ ((dash style ++ ['W']) ++
    (fixedDigits 2 value.week ++ (dash style ++ fixedDigits 1 value.weekday)))

end Internal

open Internal (dash parseFixed? stripPrefix? ordinalChars weekChars)

/-- Read exactly `YYYYDDD` in basic style or `YYYY-DDD` in extended style. -/
def parseOrdinalDateWithStyle? (style : DateStyle) (input : String) : Option OrdinalDate := do
  let chars := input.toList
  let year ← parseFixed? 4 (chars.take 4)
  let tail ← stripPrefix? (dash style) (chars.drop 4)
  let ordinal ← parseFixed? 3 tail
  let value : OrdinalDate := ⟨year, ordinal⟩
  if value.Valid then some value else none

/-- Read exactly `YYYYWwwD` in basic style or `YYYY-Www-D` in extended style. -/
def parseWeekDateWithStyle? (style : DateStyle) (input : String) : Option WeekDate := do
  let chars := input.toList
  let year ← parseFixed? 4 (chars.take 4)
  let tail ← stripPrefix? (dash style ++ ['W']) (chars.drop 4)
  let week ← parseFixed? 2 (tail.take 2)
  let rest ← stripPrefix? (dash style) (tail.drop 2)
  let weekday ← parseFixed? 1 rest
  let value : WeekDate := ⟨year, week, weekday⟩
  if value.Valid then some value else none

/-- Write the selected ordinal form for a valid date with a four-digit year. -/
def renderOrdinalDateWithStyle? (style : DateStyle) (value : OrdinalDate) : Option String :=
  if 0 ≤ value.year ∧ value.year < 10000 ∧ value.Valid then
    some (String.ofList (ordinalChars style value))
  else none

/-- Write the selected week form for a valid date with a four-digit week-year. -/
def renderWeekDateWithStyle? (style : DateStyle) (value : WeekDate) : Option String :=
  if 0 ≤ value.year ∧ value.year < 10000 ∧ value.Valid then
    some (String.ofList (weekChars style value))
  else none

/-- Read the complete extended ordinal form `YYYY-DDD`. -/
def parseOrdinalDate? (input : String) : Option OrdinalDate :=
  parseOrdinalDateWithStyle? .extended input

/-- Read the complete extended week form `YYYY-Www-D`. -/
def parseWeekDate? (input : String) : Option WeekDate :=
  parseWeekDateWithStyle? .extended input

/-- Write the extended ordinal form for a valid date with a four-digit year. -/
def renderOrdinalDate? (value : OrdinalDate) : Option String :=
  renderOrdinalDateWithStyle? .extended value

/-- Write the extended week form for a valid date with a four-digit week-year. -/
def renderWeekDate? (value : WeekDate) : Option String :=
  renderWeekDateWithStyle? .extended value

end Silmaril.Formats.ISO8601
