module

public import Silmaril.Formats.InternetDate.Defs

/-! # RFC 9110 §5.6.7 HTTP-date

`imfFixdate` reads the sender format. `recipient` also reads the two obsolete
forms with an explicit reference for RFC 850. See `docs/projects/numerics/http-mail-dates.md`.
-/

@[expose] public section

namespace Silmaril.Formats.HttpDate

open Numeric.Gregorian (CivilDate daysInMonth)
open Std.Time (Weekday)
open InternetDate (ClockTime weekday?)
open InternetDate.Internal

/-- All three representations denote UTC civil labels. -/
structure UtcDateTime where
  date : CivilDate
  time : ClockTime
  deriving DecidableEq, Repr

def UtcDateTime.Valid (value : UtcDateTime) : Prop :=
  value.date.Valid ∧ value.time.Valid ∧
    (value.time.second = 60 → value.time.hour = 23 ∧ value.time.minute = 59)

instance (value : UtcDateTime) : Decidable value.Valid :=
  inferInstanceAs (Decidable (value.date.Valid ∧ value.time.Valid ∧
    (value.time.second = 60 → value.time.hour = 23 ∧ value.time.minute = 59)))

/-- The RFC 5322 year lower bound applies to the four-digit HTTP year. -/
def UtcDateTime.InRange (value : UtcDateTime) : Prop :=
  1900 ≤ value.date.year ∧ value.date.year < 10000 ∧ value.Valid

instance (value : UtcDateTime) : Decidable value.InRange :=
  inferInstanceAs (Decidable (1900 ≤ value.date.year ∧ value.date.year < 10000 ∧ value.Valid))

/-- Bridge for ordinary UTC seconds on a nominal 86,400-second day. -/
def UtcDateTime.nominalSecond? (value : UtcDateTime) : Option Int := do
  if value.Valid ∧ value.time.second < 60 then
    let day ← value.date.toEpochDay?
    some (value.time.nominalSeconds day)
  else none

inductive Form where
  | imfFixdate | rfc850 | asctime
  deriving DecidableEq, Repr

inductive Profile where
  | imfFixdate
  | recipient (reference : UtcDateTime)
  deriving Repr

/-- The wire fields before calendar validation and two-digit year resolution. -/
structure Syntax where
  form : Form
  weekday : Weekday
  year : Nat
  month : Nat
  day : Nat
  time : ClockTime
  deriving DecidableEq, Repr

namespace Internal

def clock : Parser ClockTime := do
  let (hour, minute) ← readHourMinute
  let second ← readSecond
  pure ⟨hour, minute, second⟩

def imfFixdate : Parser Syntax := do
  let weekday ← readWeekday shortWeekdayNames true
  literal ", "
  let day ← digits 2
  literal " "
  let month ← readName monthNames true
  literal " "
  let year ← digits 4
  literal " "
  let time ← clock
  literal " GMT"
  pure ⟨.imfFixdate, weekday, year, month, day, time⟩

def rfc850 : Parser Syntax := do
  let weekday ← readWeekday weekdayNames true
  literal ", "
  let day ← digits 2
  literal "-"
  let month ← readName monthNames true
  literal "-"
  let year ← digits 2
  literal " "
  let time ← clock
  literal " GMT"
  pure ⟨.rfc850, weekday, year, month, day, time⟩

def asctime : Parser Syntax := do
  let weekday ← readWeekday shortWeekdayNames true
  literal " "
  let month ← readName monthNames true
  literal " "
  let day ← digits 2 <|> (literal " " *> digits 1)
  literal " "
  let time ← clock
  literal " "
  let year ← digits 4
  pure ⟨.asctime, weekday, year, month, day, time⟩

def syntaxParser : Parser Syntax := imfFixdate <|> rfc850 <|> asctime

end Internal

/-- Read the complete, case-sensitive §5.6.7 wire grammar. -/
def parseSyntax? (input : String) : Option Syntax := runAll? Internal.syntaxParser input

/-- The cutoff is the same UTC civil time 50 calendar years later, with
    February 29 clamped to February 28 if the anniversary year is common. -/
def cutoff (reference : UtcDateTime) : UtcDateTime :=
  let year := reference.date.year + 50
  let month := reference.date.month
  ⟨⟨year, month, min reference.date.day (daysInMonth year month)⟩, reference.time⟩

/-- Strict lexicographic comparison within a civil year, including second 60. -/
def laterInYear (month day : Nat) (time : ClockTime) (bound : UtcDateTime) : Prop :=
  month > bound.date.month ∨ month = bound.date.month ∧
    (day > bound.date.day ∨ day = bound.date.day ∧
      (time.hour > bound.time.hour ∨ time.hour = bound.time.hour ∧
        (time.minute > bound.time.minute ∨ time.minute = bound.time.minute ∧
          time.second > bound.time.second)))

instance (month day : Nat) (time : ClockTime) (bound : UtcDateTime) :
    Decidable (laterInYear month day time bound) := by
  unfold laterInYear
  infer_instance

/-- Latest year with the given suffix whose civil coordinates do not exceed
    the cutoff. Calendar and weekday validation follow century selection. -/
def expandYear (bound : UtcDateTime) (suffix month day : Nat) (time : ClockTime) : Int :=
  let candidate := bound.date.year - (bound.date.year - (suffix : Int)) % 100
  if candidate = bound.date.year ∧ laterInYear month day time bound then
    candidate - 100
  else candidate

def Internal.checkResolved (fields : Syntax) (year : Int) : Option UtcDateTime :=
  let value : UtcDateTime := ⟨⟨year, fields.month, fields.day⟩, fields.time⟩
  if value.InRange ∧ weekday? value.date = some fields.weekday then some value else none

/-- Enforce the profile and validate the resolved date, weekday and clock. -/
def resolve? (profile : Profile) (fields : Syntax) : Option UtcDateTime :=
  match profile, fields.form with
  | _, .imfFixdate | .recipient _, .asctime => Internal.checkResolved fields fields.year
  | .recipient reference, .rfc850 =>
    if reference.Valid ∧ fields.year < 100 then
      Internal.checkResolved fields (expandYear (cutoff reference) fields.year fields.month fields.day fields.time)
    else none
  | .imfFixdate, _ => none

/-- Parse an HTTP field value as defined by §5.5, after field-line processing. -/
def parse? (profile : Profile) (input : String) : Option UtcDateTime :=
  (parseSyntax? input).bind (resolve? profile)

/-- Boundary adapter for an extracted field-line value with HTTP OWS. -/
def parseFieldLineValue? (profile : Profile) (input : String) : Option UtcDateTime :=
  let chars := input.toList.dropWhile isWsp
  parse? profile (String.ofList ((chars.reverse.dropWhile isWsp).reverse))

/-- Generate IMF-fixdate, calculating the weekday from the Gregorian date. -/
def render? (value : UtcDateTime) : Option String := do
  if value.InRange then
    let weekday ← weekday? value.date
    let date := value.date
    let time := value.time
    some (shortWeekdayName weekday ++ ", " ++ padded 2 date.day ++ " " ++
      monthName date.month ++ " " ++ padded 4 date.year.toNat ++ " " ++
      padded 2 time.hour ++ ":" ++ padded 2 time.minute ++ ":" ++ padded 2 time.second ++ " GMT")
  else none

end Silmaril.Formats.HttpDate
