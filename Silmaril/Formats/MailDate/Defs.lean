module

public import Silmaril.Formats.InternetDate.Defs

/-! # RFC 5322 §3.3 Internet Message Format date-time

`modern` accepts numeric zones. `namedZoneInterop` also accepts the named fixed
offsets of §4.3 as amended by verified erratum 6639. See the coverage of FWS,
comments and obsolete productions in `docs/projects/numerics/http-mail-dates.md`.
-/

@[expose] public section

namespace Silmaril.Formats.MailDate

open Numeric.Gregorian (CivilDate)
open Std.Time (Weekday)
open InternetDate (ClockTime weekday?)
open InternetDate.Internal

inductive NamedZone where
  | ut | gmt | edt | est | cdt | cst | mdt | mst | pdt | pst
  deriving DecidableEq, Repr

def NamedZone.offsetMinutes : NamedZone → Int
  | .ut | .gmt => 0
  | .edt => -240
  | .est | .cdt => -300
  | .cst | .mdt => -360
  | .mst | .pdt => -420
  | .pst => -480

inductive Zone where
  | numeric (minutes : Int)
  | unknownLocalOffset
  | named (name : NamedZone)
  deriving DecidableEq, Repr

/-- UTC is the stated time minus this many minutes, even for `-0000`. -/
def Zone.offsetMinutes : Zone → Int
  | .numeric minutes => minutes
  | .unknownLocalOffset => 0
  | .named name => name.offsetMinutes

/-- The local offset is unspecified by `-0000`. -/
def Zone.localOffsetMinutes? : Zone → Option Int
  | .unknownLocalOffset => none
  | zone => some zone.offsetMinutes

/-- Interpret a sign and two pairs of ASCII digits under §3.3. -/
def numericZone? (negative : Bool) (hour minute : Nat) : Option Zone :=
  if hour < 100 ∧ minute < 60 then
    let magnitude : Int := hour * 60 + minute
    if negative then
      if magnitude = 0 then some .unknownLocalOffset else some (.numeric (-magnitude))
    else some (.numeric magnitude)
  else none

inductive Profile where
  | modern
  | namedZoneInterop
  deriving DecidableEq, Repr

structure TimeOfDay where
  hour : Nat
  minute : Nat
  second : Option Nat
  deriving DecidableEq, Repr

/-- Use zero for range validation when the seconds field is omitted. -/
def TimeOfDay.clock (time : TimeOfDay) : ClockTime :=
  ⟨time.hour, time.minute, time.second.getD 0⟩

structure DateTime where
  weekday : Option Weekday
  date : CivilDate
  time : TimeOfDay
  zone : Zone
  deriving DecidableEq, Repr

/-- Calendar, weekday and numeric bounds, with leap labels checked against the
    end of a UTC day after applying the offset. -/
def DateTime.Valid (value : DateTime) : Prop :=
  1900 ≤ value.date.year ∧ value.date.Valid ∧
    (value.weekday = none ∨ weekday? value.date = value.weekday) ∧
    value.time.clock.Valid ∧ value.zone.offsetMinutes.natAbs ≤ 5999 ∧
    (value.time.second = some 60 →
      ((value.time.clock.minuteOfDay : Int) - value.zone.offsetMinutes) % 1440 = 1439)

instance (value : DateTime) : Decidable value.Valid := by
  unfold DateTime.Valid
  infer_instance

/-- Project a validated, explicitly stated ordinary second onto the nominal UTC
    scale. Consult `zone` separately for local-offset provenance. -/
def DateTime.nominalUtcSecond? (value : DateTime) : Option Int := do
  let second ← value.time.second
  if value.Valid ∧ second < 60 then
    let day ← value.date.toEpochDay?
    some (value.time.clock.nominalSeconds day - value.zone.offsetMinutes * 60)
  else none

namespace Internal

/-- Modern FWS allows at most one CRLF, followed by at least one WSP. -/
def fws : Parser Unit := fun chars =>
  let rest := chars.dropWhile isWsp
  match rest with
  | '\r' :: '\n' :: c :: tail =>
    if isWsp c then some ((), tail.dropWhile isWsp) else none
  | _ => if rest = chars then none else some ((), rest)

def vchar (c : Char) : Bool := 33 ≤ c.toNat && c.toNat ≤ 126

/-- Read the whole optional trailing CFWS. At depth zero only FWS and comments
    are allowed. A fold opens a continuation that must contain non-WSP. -/
def trailingCfws : List Char → Nat → Bool → Bool
  | [], depth, folded => depth == 0 && !folded
  | '(' :: rest, depth, _ => trailingCfws rest (depth + 1) false
  | ')' :: rest, depth + 1, _ => trailingCfws rest depth false
  | '\\' :: c :: rest, depth + 1, _ => (vchar c || isWsp c) && trailingCfws rest (depth + 1) false
  | '\r' :: '\n' :: tail@(c :: _), depth, folded =>
    !folded && isWsp c && trailingCfws tail depth true
  | c :: rest, depth, folded =>
    if isWsp c then trailingCfws rest depth folded
    else depth > 0 && vchar c && c != ')' && c != '\\' && trailingCfws rest depth false

def numericZone : Parser Zone := do
  fws
  let negative ← (literal "-" *> pure true) <|> (literal "+" *> pure false)
  let hour ← digits 2
  let minute ← digits 2
  StateT.lift (numericZone? negative hour minute)

def namedZones : List (String × NamedZone) :=
  [("UT", .ut), ("GMT", .gmt), ("EDT", .edt), ("EST", .est), ("CDT", .cdt), ("CST", .cst),
   ("MDT", .mdt), ("MST", .mst), ("PDT", .pdt), ("PST", .pst)]

def namedZone : Parser Zone := do
  let _ ← optional fws
  let index ← readName (namedZones.map Prod.fst) false
  let entry ← StateT.lift namedZones[index - 1]?
  pure (.named entry.2)

def zone (profile : Profile) : Parser Zone :=
  match profile with
  | .modern => numericZone
  | .namedZoneInterop => numericZone <|> namedZone

def year : Parser Nat := fun chars => do
  let digitChars := chars.takeWhile Char.isDigit
  if digitChars.length < 4 then none else
    let year ← Numeric.DecimalText.parseNat digitChars
    some (year, chars.drop digitChars.length)

def dateTime (profile : Profile) : Parser DateTime := do
  let _ ← optional fws
  let weekday ← optional (readWeekday shortWeekdayNames false <* literal ",")
  -- When the optional weekday was present, the day can carry its own FWS.
  if weekday.isSome then
    let _ ← optional fws
  let day ← digits 2 <|> digits 1
  fws
  let month ← readName monthNames false
  fws
  let fullYear ← year
  fws
  let (hour, minute) ← readHourMinute
  let second ← optional readSecond
  let offset ← zone profile
  pure ⟨weekday, ⟨fullYear, month, day⟩, ⟨hour, minute, second⟩, offset⟩

end Internal

/-- Read the complete date-time field body and require semantic validity. -/
def parse? (profile : Profile) (input : String) : Option DateTime := do
  let (value, rest) ← (Internal.dateTime profile).run input.toList
  if Internal.trailingCfws rest 0 false = true ∧ value.Valid then some value else none

end Silmaril.Formats.MailDate
