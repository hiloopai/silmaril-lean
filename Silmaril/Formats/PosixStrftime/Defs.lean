module

public import Silmaril.Numeric.Gregorian.Defs

/-! # A text profile of POSIX.1-2024 `strftime`

See `docs/projects/numerics/posix-strftime.md` for the source pins and domains.
-/

@[expose] public section

namespace Silmaril.Formats.PosixStrftime

open Numeric.Gregorian (CivilDate)

/-- The profile admits these unmodified directives. -/
inductive Directive where
  | year | month | day | date | hour | minute | second | time
  | meridiem | offset | zone | percent
  deriving DecidableEq, Repr

def Directive.code : Directive → Char
  | .year => 'Y'
  | .month => 'm'
  | .day => 'd'
  | .date => 'F'
  | .hour => 'H'
  | .minute => 'M'
  | .second => 'S'
  | .time => 'T'
  | .meridiem => 'p'
  | .offset => 'z'
  | .zone => 'Z'
  | .percent => '%'

def Directive.ofCode? : Char → Option Directive
  | 'Y' => some .year
  | 'm' => some .month
  | 'd' => some .day
  | 'F' => some .date
  | 'H' => some .hour
  | 'M' => some .minute
  | 'S' => some .second
  | 'T' => some .time
  | 'p' => some .meridiem
  | 'z' => some .offset
  | 'Z' => some .zone
  | '%' => some .percent
  | _ => none

/-- A format token. A percent in the output is spelled `%%` in the pattern. -/
inductive Token where
  | ordinary (char : Char) (notPercent : char ≠ '%') (notNul : char ≠ '\x00')
  | conversion (directive : Directive)
  deriving DecidableEq, Repr

def Token.spelling : Token → List Char
  | .ordinary char _ _ => [char]
  | .conversion directive => ['%', directive.code]

/-- The format text spelled by the token sequence. -/
def spell (tokens : List Token) : String := String.ofList (tokens.flatMap Token.spelling)

inductive Error where
  | nulInPattern
  | danglingPercent
  | outsideProfile (charAfterPercent : Char)
  | invalidDate
  | invalidClock
  | yearOutOfRange (year : Int)
  deriving DecidableEq, Repr

namespace Internal

def scan : List Char → Except Error (List Token)
  | [] => .ok []
  | char :: rest =>
    if percent : char = '%' then
      match rest with
      | [] => .error .danglingPercent
      | code :: tail =>
        if code = '\x00' then .error .nulInPattern
        else match Directive.ofCode? code with
          | none => .error (.outsideProfile code)
          | some directive => (scan tail).map (Token.conversion directive :: ·)
    else if nul : char = '\x00' then .error .nulInPattern
    else (scan rest).map (Token.ordinary char percent nul :: ·)

end Internal

/-- Compile format text into tokens. The input contains no C terminator. -/
def compile (pattern : String) : Except Error (List Token) := Internal.scan pattern.toList

/-- Text supplied by the caller, with no embedded NUL. -/
abbrev Text := {text : String // '\x00' ∉ text.toList}

/-- The `LC_TIME` data used by `%p`. -/
structure Locale where
  am : Text
  pm : Text

/-- The POSIX locale, also the AM/PM spelling in the C locale. -/
def Locale.posix : Locale := ⟨⟨"AM", by decide⟩, ⟨"PM", by decide⟩⟩

/-- Signed whole minutes east of UTC, with magnitude below 24 hours. -/
abbrev OffsetMinutes := {minutes : Int // minutes.natAbs < 1440}

/-- The offset and zone label already selected for the input reading. An absent
    offset or label means that its corresponding directive emits empty text. -/
structure Context where
  locale : Locale
  offset : Option OffsetMinutes := none
  zone : Option Text := none

/-- Gregorian civil fields, with 1-based month/day and a 24-hour clock.
    Second 60 is admitted as a field value. -/
structure BrokenDown where
  date : CivilDate
  hour : Nat
  minute : Nat
  second : Nat
  deriving DecidableEq, Repr

namespace BrokenDown

def ClockValid (time : BrokenDown) : Prop :=
  time.hour < 24 ∧ time.minute < 60 ∧ time.second ≤ 60

instance (time : BrokenDown) : Decidable time.ClockValid :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The portable four-digit domain of the bare `%F` directive. -/
def YearCovered (time : BrokenDown) : Prop := 1000 ≤ time.date.year ∧ time.date.year < 10000

instance (time : BrokenDown) : Decidable time.YearCovered :=
  inferInstanceAs (Decidable (_ ∧ _))

end BrokenDown

namespace Internal

def paddedDigits (width value : Nat) : List Char :=
  let digits := Nat.toDigits 10 value
  List.replicate (width - digits.length) '0' ++ digits

def yearChars (date : CivilDate) : List Char := paddedDigits 4 date.year.toNat

def dateChars (date : CivilDate) : List Char :=
  yearChars date ++ ['-'] ++ paddedDigits 2 date.month ++ ['-'] ++ paddedDigits 2 date.day

def timeChars (time : BrokenDown) : List Char :=
  paddedDigits 2 time.hour ++ [':'] ++ paddedDigits 2 time.minute ++ [':'] ++
    paddedDigits 2 time.second

def offsetChars (offset : OffsetMinutes) : List Char :=
  let magnitude := offset.val.natAbs
  let sign := if offset.val < 0 then '-' else '+'
  sign :: (paddedDigits 2 (magnitude / 60) ++ paddedDigits 2 (magnitude % 60))

def directiveChars (context : Context) (time : BrokenDown) : Directive → List Char
  | .year => yearChars time.date
  | .month => paddedDigits 2 time.date.month
  | .day => paddedDigits 2 time.date.day
  | .date => dateChars time.date
  | .hour => paddedDigits 2 time.hour
  | .minute => paddedDigits 2 time.minute
  | .second => paddedDigits 2 time.second
  | .time => timeChars time
  | .meridiem => (if time.hour < 12 then context.locale.am else context.locale.pm).val.toList
  | .offset => context.offset.elim [] offsetChars
  | .zone => context.zone.elim [] (fun text => text.val.toList)
  | .percent => ['%']

def tokenChars (context : Context) (time : BrokenDown) : Token → List Char
  | .ordinary char _ _ => [char]
  | .conversion directive => directiveChars context time directive

end Internal

/-- Render compiled tokens after validating the whole reading. -/
def render (context : Context) (time : BrokenDown) (tokens : List Token) : Except Error String :=
  if ¬ time.date.Valid then .error .invalidDate
  else if ¬ time.ClockValid then .error .invalidClock
  else if ¬ time.YearCovered then .error (.yearOutOfRange time.date.year)
  else .ok (String.ofList (tokens.flatMap (Internal.tokenChars context time)))

/-- Compile the complete pattern and render it with the supplied context. -/
def format (context : Context) (time : BrokenDown) (pattern : String) : Except Error String := do
  render context time (← compile pattern)

end Silmaril.Formats.PosixStrftime
