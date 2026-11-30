module

public import Std.Time.Date.Unit.Weekday
public import Silmaril.Numeric.DecimalText
public import Silmaril.Numeric.Gregorian.ISODate.Defs

/-! # Shared terminals and civil clock labels for HTTP and mail dates -/

@[expose] public section

namespace Silmaril.Formats.InternetDate

open Numeric.Gregorian (CivilDate WeekDate)
open Std.Time (Weekday)

/-- Convert the ISO week-date's Monday-based ordinal to a weekday name. -/
def weekdayOfEpochDay (day : Int) : Weekday :=
  .ofOrdinal ⟨(WeekDate.ofEpochDay day).weekday, by
    simp only [WeekDate.ofEpochDay]
    omega⟩

/-- Weekday of a valid Gregorian date. -/
def weekday? (date : CivilDate) : Option Weekday :=
  date.toEpochDay?.map weekdayOfEpochDay

/-- Clock label at whole-second precision. Second 60 is a leap label. -/
structure ClockTime where
  hour : Nat
  minute : Nat
  second : Nat
  deriving DecidableEq, Repr

def ClockTime.Valid (time : ClockTime) : Prop :=
  time.hour < 24 ∧ time.minute < 60 ∧ time.second ≤ 60

instance (time : ClockTime) : Decidable time.Valid :=
  inferInstanceAs (Decidable (time.hour < 24 ∧ time.minute < 60 ∧ time.second ≤ 60))

def ClockTime.minuteOfDay (time : ClockTime) : Nat := time.hour * 60 + time.minute

/-- Nominal whole seconds, for ordinary clock labels on a valid epoch day. -/
def ClockTime.nominalSeconds (time : ClockTime) (epochDay : Int) : Int :=
  epochDay * 86400 + (time.minuteOfDay : Int) * 60 + time.second

namespace Internal

abbrev Parser := StateT (List Char) Option

def isWsp (c : Char) : Bool := c == ' ' || c == '\t'

/-- Accept only a complete parse. -/
def runAll? {α : Type} (parser : Parser α) (input : String) : Option α :=
  match parser.run input.toList with
  | some (value, []) => some value
  | _ => none

def literal (token : String) : Parser Unit := fun chars =>
  if chars.take token.length = token.toList then some ((), chars.drop token.length)
  else none

def digits (width : Nat) : Parser Nat := fun chars => do
  let digitChars := chars.take width
  if digitChars.length ≠ width then none else
    let value ← Numeric.DecimalText.parseNat digitChars
    some (value, chars.drop width)

def padded (width value : Nat) : String :=
  let numeral := toString value
  String.ofList (List.replicate (width - numeral.length) '0') ++ numeral

def monthNames : List String :=
  ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]

def weekdayNames : List String :=
  ["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday"]

def shortWeekdayNames : List String :=
  weekdayNames.map fun name => String.ofList (name.toList.take 3)

def monthName (month : Nat) : String := monthNames[month - 1]?.getD ""

def shortWeekdayName (weekday : Weekday) : String :=
  shortWeekdayNames[weekday.toNat - 1]?.getD ""

def readName (names : List String) (caseSensitive : Bool) : Parser Nat := fun chars => do
  let fold := if caseSensitive then id else List.map Char.toLower
  let (name, index) ← names.zipIdx.find? fun (name, _) =>
    fold (chars.take name.length) == fold name.toList
  some (index + 1, chars.drop name.length)

def readWeekday (names : List String) (caseSensitive : Bool) : Parser Weekday := do
  let index ← readName names caseSensitive
  StateT.lift (Weekday.ofNat? index)

def readHourMinute : Parser (Nat × Nat) := do
  let hour ← digits 2
  literal ":"
  let minute ← digits 2
  pure (hour, minute)

def readSecond : Parser Nat := do
  literal ":"
  digits 2

end Internal

end Silmaril.Formats.InternetDate
