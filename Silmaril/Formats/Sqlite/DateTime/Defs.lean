module

public import Silmaril.Numeric.Gregorian.Defs
public import Silmaril.Semantics.SQLite.Relational.Value.Defs

/-! # SQLite 3.54.1 fixed date/time core

The state transitions follow `src/date.c`. See `docs/projects/databases/sqlite-datetime-core.md`
for the source pin, input profile and observations.
-/

@[expose] public section

namespace Silmaril.Formats.Sqlite.DateTime

open Numeric.Gregorian (CivilDate daysInMonth)
open Silmaril.SQLite.Relational (SqlValue)

/-- The seven public SQLite date/time scalar functions. -/
inductive Function where
  | date | time | datetime | julianday | unixepoch | strftime | timediff
  deriving DecidableEq, Repr

/-- The registered arity, independently of the connection's argument limit. -/
def Function.acceptsArity : Function → Nat → Bool
  | .timediff, argc => argc == 2
  | _, _ => true

/-- Arity errors occur during SQL resolution. Runtime errors carry a SQLite
result code and message, for example from a context-dependent operation. -/
inductive SqlError where
  | wrongArity (function : Function) (actual : Nat)
  | runtime (code : Nat) (message : String)
  deriving DecidableEq, Repr

/-- Dependencies outside the fixed evaluator's observation profile. -/
inductive Unsupported where
  | function (function : Function)
  | currentTime
  | numericTimeValue
  | modifiers
  | inputEncoding
  | nonfiniteFraction
  deriving DecidableEq, Repr

inductive EvalResult where
  | value (value : SqlValue)
  | sqlError (error : SqlError)
  | unsupported (reason : Unsupported)
  deriving DecidableEq

/-- Shared SQL call boundary. Clock, timezone and execution context can be
supplied by a separate module without changing the SQL call or result types. -/
abbrev Evaluator (Context : Type) := Context → Function → List SqlValue → EvalResult

/-- Integer milliseconds from Julian day zero at noon. Intermediate values
may lie outside SQLite's supported interval. -/
abbrev IJD := Int

def msPerDay : Int := 86400000
def noonOffset : Int := 43200000
def unixEpoch : IJD := 210866760000000
def maxIJD : IJD := 464269060799999

def validIJD (jd : IJD) : Bool := decide (0 ≤ jd ∧ jd ≤ maxIJD)

/-- The civil day containing `jd`, relative to 1970-01-01, and its
millisecond of day measured from midnight. -/
def splitIJD (jd : IJD) : Int × Int :=
  let sinceUnix := jd - unixEpoch
  (sinceUnix / msPerDay, sinceUnix % msPerDay)

/-- Embed the start of an epoch day in the iJD grid. -/
def midnight (epochDay : Int) : IJD := unixEpoch + epochDay * msPerDay

/-- Convert a local iJD with a known offset east of UTC to UTC. -/
def applyTimezoneOffset (jd : IJD) (minutes : Int) : IJD := jd - minutes * 60000

/-- Time fields in the source cache. The seconds retain their binary64 value
until the time is computed again from iJD. -/
structure HMS where
  hour : Int
  minute : Int
  seconds : Float.Model
  deriving DecidableEq

inductive StateError where
  | invalidDate
  | nonfiniteSeconds
  deriving DecidableEq, Repr

/-- The source caches can coexist. `iJD` models `validJD` independently of the
range check; `ymd`, `hms` and `rawSeconds` model `validYMD`, `validHMS` and
`rawS`. A pending timezone offset is nonzero. `isUtc` independently records
known UTC, including an explicit zero offset. `nFloor` survives cache clearing. -/
structure DateState where
  iJD : Option IJD := none
  ymd : Option CivilDate := none
  hms : Option HMS := none
  tzMinutes : Int := 0
  rawSeconds : Option Float.Model := none
  nFloor : Nat := 0
  isUtc : Bool := false
  isLocal : Bool := false
  useSubsec : Bool := false
  error : Option StateError := none
  deriving DecidableEq

/-- Day-of-month overflow retained for SQLite's later `floor` modifier. -/
def floorDays (date : CivilDate) : Nat :=
  date.day - daysInMonth date.year date.month

/-- SQLite rounds binary64 seconds on the millisecond grid, with a rounding
of each arithmetic operation before the truncating conversion. -/
def secondsToMilliseconds (seconds : Float.Model) : Int :=
  (seconds * Float.Model.ofNat 1000 + Float.Model.ofScientific 5 (-1)).toInt64.toInt

namespace DateState

/-- Invalidate the civil caches and drop the pending numeric timezone offset. -/
def clearYMD_HMS_TZ (state : DateState) : DateState :=
  { state with ymd := none, hms := none, tzMinutes := 0 }

def defaultDate : CivilDate := ⟨2000, 1, 1⟩

/-- Compute iJD on demand. A present iJD takes precedence over raw seconds.
The Gregorian month start plus the day field admits SQLite's day overflow.
A nonzero timezone offset is applied after the time contribution is rounded. -/
def computeJD (state : DateState) : DateState := Id.run do
  if state.iJD.isSome || state.error.isSome then return state
  let mut state := state
  let mut date := state.ymd.getD defaultDate
  if let some hms := state.hms then
    if state.ymd.isNone && hms.hour == 24 then
      state := { state with hms := some { hms with hour := 0 } }
      date := { defaultDate with day := 2 }
  if date.year < -4713 || date.year > 9999 || state.rawSeconds.isSome then
    return { error := some .invalidDate }
  let some monthStart := ({ date with day := 1 } : CivilDate).toEpochDay?
    | return { error := some .invalidDate }
  let jd := midnight (monthStart + date.day - 1)
  let some hms := state.hms | return { state with iJD := some jd }
  if !hms.seconds.isFinite then return { error := some .nonfiniteSeconds }
  let jd := jd + hms.hour * 3600000 + hms.minute * 60000 + secondsToMilliseconds hms.seconds
  if state.tzMinutes == 0 then return { state with iJD := some jd }
  return { state.clearYMD_HMS_TZ with
    iJD := some (applyTimezoneOffset jd state.tzMinutes), isUtc := true, isLocal := false }

/-- Fill YMD on demand. With no iJD SQLite supplies 2000-01-01. -/
def computeYMD (state : DateState) : DateState :=
  if state.ymd.isSome || state.error.isSome then state else
    match state.iJD with
    | none => { state with ymd := some defaultDate }
    | some jd =>
      if validIJD jd then { state with ymd := some (CivilDate.ofEpochDay (splitIJD jd).1) }
      else { error := some .invalidDate }

/-- Fill HMS on demand using iJD when the source HMS cache is absent. -/
def computeHMS (state : DateState) : DateState :=
  if state.hms.isSome || state.error.isSome then state else
    let state := state.computeJD
    match state.iJD with
    | none => state
    | some jd =>
      -- C's remainder is truncated before an intermediate iJD is range-checked.
      let dayMs := (jd + noonOffset).tmod msPerDay
      let dayMin := dayMs.tdiv 60000
      let seconds := Float.Model.ofInt (dayMs.tmod 60000) / Float.Model.ofNat 1000
      { state with
        hms := some ⟨dayMin.tdiv 60, dayMin.tmod 60, seconds⟩
        rawSeconds := none }

/-- Match the source's YMD-before-HMS cache fill order. -/
def computeYMD_HMS (state : DateState) : DateState := state.computeYMD.computeHMS

/-- The post-modifier step of `isDate`. `argc` counts the time-value and its
modifiers. With one argument, days over 28 are recomputed later from iJD. -/
def finish (state : DateState) (argc : Nat) : Except StateError DateState := do
  let state := state.computeJD
  if let some error := state.error then throw error
  let some jd := state.iJD | throw .invalidDate
  if !validIJD jd then throw .invalidDate
  return if argc == 1 && state.ymd.any (·.day > 28) then { state with ymd := none } else state

end DateState

namespace Internal

def isSpace (c : Char) : Bool := c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13)

def digits (width min max : Nat) (input : List Char) : Option (Nat × List Char) := do
  let head := input.take width
  if head.length != width || !head.all Char.isDigit then none else
    let value := head.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
    if min ≤ value && value ≤ max then some (value, input.drop width) else none

def consume (c : Char) : List Char → Option (List Char)
  | x :: xs => if c == x then some xs else none
  | [] => none

def parseTimezone (input : List Char) : Option (Int × Bool) := do
  match input.dropWhile isSpace with
  | [] => some (0, false)
  | 'Z' :: rest | 'z' :: rest =>
    if (rest.dropWhile isSpace).isEmpty then some (0, true) else none
  | sign :: rest =>
    if sign != '+' && sign != '-' then none else
      let (hour, rest) ← digits 2 0 14 rest
      let (minute, rest) ← digits 2 0 59 (← consume ':' rest)
      if !(rest.dropWhile isSpace).isEmpty then none else
        let offset : Int := hour * 60 + minute
        some (if sign == '-' then -offset else offset, offset == 0)

def parseFraction (input : List Char) : Float.Model × List Char := Id.run do
  let zero := Float.Model.ofNat 0
  let '.' :: first :: rest := input | return (zero, input)
  if !first.isDigit then return (zero, input)
  let ten := Float.Model.ofNat 10
  let limit := Float.Model.ofScientific 999 (-3)
  let mut numerator := zero
  let mut scale := Float.Model.ofNat 1
  let digits := first :: rest
  for c in digits.takeWhile Char.isDigit do
    -- The source adds the ASCII code before subtracting the code for '0'.
    numerator := numerator * ten + Float.Model.ofNat c.toNat - Float.Model.ofNat '0'.toNat
    scale := scale * ten
  let fraction := numerator / scale
  return (if fraction > limit then limit else fraction, digits.dropWhile Char.isDigit)

def parseSeconds (input : List Char) : Option (Nat × Float.Model × List Char) := do
  match input with
  | ':' :: rest =>
    let (seconds, rest) ← digits 2 0 59 rest
    let (fraction, rest) := parseFraction rest
    return (seconds, fraction, rest)
  | _ => return (0, Float.Model.ofNat 0, input)

def parseHMS (input : List Char) : Option DateState := do
  let (hour, rest) ← digits 2 0 24 input
  let (minute, rest) ← digits 2 0 59 (← consume ':' rest)
  let (seconds, fraction, rest) ← parseSeconds rest
  if hour == 24 && (minute != 0 || seconds != 0 || fraction != Float.Model.ofNat 0) then none else
    let (offset, isUtc) ← parseTimezone rest
    return {
      hms := some ⟨hour, minute, Float.Model.ofNat seconds + fraction⟩
      tzMinutes := offset
      isUtc := isUtc }

def nextDay (date : CivilDate) : CivilDate :=
  let day := date.day + 1
  let maxDay := daysInMonth date.year date.month
  if day ≤ maxDay then { date with day := day }
  else if date.month < 12 then { date with month := date.month + 1, day := day - maxDay }
  else ⟨date.year + 1, 1, day - maxDay⟩

def parseYMD (input : List Char) : Option DateState := do
  let (negative, input) := match input with
    | '-' :: rest => (true, rest)
    | _ => (false, input)
  let (year, rest) ← digits 4 0 9999 input
  let (month, rest) ← digits 2 1 12 (← consume '-' rest)
  let (day, rest) ← digits 2 1 31 (← consume '-' rest)
  let rest := rest.dropWhile (fun c => isSpace c || c == 'T')
  let state ← if rest.isEmpty then some ({} : DateState) else parseHMS rest
  let date : CivilDate := ⟨year, month, day⟩
  -- The rollover at 24:00 operates on the unsigned year field before the sign is applied.
  let (date, state) := match state.hms with
    | some hms =>
      if hms.hour == 24 then (nextDay date, { state with hms := some { hms with hour := 0 } })
      else (date, state)
    | none => (date, state)
  let date := if negative then { date with year := -date.year } else date
  let state := { state with ymd := some date, nFloor := floorDays date }
  return if state.tzMinutes == 0 then state else state.computeJD

def cString (bytes : ByteArray) : List Char :=
  (bytes.data.toList.takeWhile (· != 0)).map (Char.ofNat ·.toNat)

def parseFixed (input : List Char) : Option DateState :=
  (parseYMD input).orElse fun _ => parseHMS input

def dropSign : List Char → List Char
  | '+' :: rest | '-' :: rest => rest
  | input => input

/-- Recognize the lexical domain of `sqlite3AtoF` here. The numeric slice
will supply the mantissa/exponent conversion and its rounding. -/
def isNumericText (input : List Char) : Bool := Id.run do
  let input := dropSign (input.dropWhile isSpace)
  let integer := input.takeWhile Char.isDigit
  let rest := input.dropWhile Char.isDigit
  let (fraction, rest) := match rest with
    | '.' :: tail => (tail.takeWhile Char.isDigit, tail.dropWhile Char.isDigit)
    | _ => ([], rest)
  if integer.isEmpty && fraction.isEmpty then return false
  let rest ← match rest with
    | 'e' :: tail | 'E' :: tail =>
      let exp := dropSign tail
      if exp.head?.any Char.isDigit then pure (exp.dropWhile Char.isDigit) else return false
    | _ => pure rest
  return (rest.dropWhile isSpace).isEmpty

def zeroPad (width value : Nat) : String :=
  let digits := toString (value % 10^width)
  String.ofList (List.replicate (width - digits.length) '0') ++ digits

end Internal

open Internal

/-- The date and time branches of `parseDateOrTime`. A nonzero offset on a
full date-time is applied here. A time-only offset remains pending for `computeJD`. -/
def parseFixedText (text : String) : Option DateState := parseFixed (cString text.toUTF8)

/-- The source time grammar in isolation, also used by signed time modifiers. -/
def parseFixedTime (text : String) : Option DateState := parseHMS (cString text.toUTF8)

/-- Render cached civil fields using SQLite's fixed decimal widths. -/
def formatDate (date : CivilDate) : String :=
  (if date.year < 0 then "-" else "") ++ zeroPad 4 date.year.natAbs ++ "-" ++
    zeroPad 2 date.month ++ "-" ++ zeroPad 2 date.day

/-- Whole seconds truncate the cached value. Subsecond rendering rounds that
same value to milliseconds, as in SQLite's output functions. -/
def formatTime (hms : HMS) (useSubsec : Bool) : String :=
  let hhmm := zeroPad 2 hms.hour.toNat ++ ":" ++ zeroPad 2 hms.minute.toNat ++ ":"
  if useSubsec then
    let ms := (secondsToMilliseconds hms.seconds).toNat
    hhmm ++ zeroPad 2 (ms / 1000) ++ "." ++ zeroPad 3 ms
  else hhmm ++ zeroPad 2 (hms.seconds.toUInt64.toNat)

/-- Render a state after `finish`, filling only the caches required by the function. -/
def renderCivil (function : Function) (state : DateState) : Option String :=
  match function with
  | .date => state.computeYMD.ymd.map formatDate
  | .time => state.computeHMS.hms.map (formatTime · state.useSubsec)
  | .datetime => do
    let state := state.computeYMD_HMS
    return formatDate (← state.ymd) ++ " " ++ formatTime (← state.hms) state.useSubsec
  | _ => none

def Internal.evalFixedText (function : Function) (bytes : ByteArray) (mods : List SqlValue) :
    EvalResult :=
  let input := cString bytes
  match parseFixed input with
  | some state =>
    if !mods.isEmpty then .unsupported .modifiers else
      match state.finish 1 with
      | .error .invalidDate => .value .null
      | .error .nonfiniteSeconds => .unsupported .nonfiniteFraction
      | .ok state => .value ((renderCivil function state).elim .null (.text ∘ .utf8))
  | none =>
    let name := String.ofList (input.map Char.toLower)
    if name == "now" || name == "subsec" || name == "subsecond" then .unsupported .currentTime
    else if isNumericText input then .unsupported .numericTimeValue
    else .value .null

/-- Evaluate `date`, `time` and `datetime` with a fixed UTF-8 time-value and
no modifiers. Blob arguments use the UTF-8 connection's text coercion.
Resolve arity and unconditional NULL cases at the common call boundary. -/
def evalFixed (function : Function) (args : List SqlValue) : EvalResult :=
  if !function.acceptsArity args.length then .sqlError (.wrongArity function args.length) else
    match function, args with
    | _, .null :: _ | .strftime, [] => .value .null
    | .date, [] | .time, [] | .datetime, [] => .unsupported .currentTime
    | .date, arg :: mods | .time, arg :: mods | .datetime, arg :: mods =>
      match arg with
      | .text ⟨.utf8, bytes⟩ | .blob bytes => evalFixedText function bytes mods
      | .text _ => .unsupported .inputEncoding
      | .integer _ | .real _ => .unsupported .numericTimeValue
      | .null => .value .null
    | _, _ => .unsupported (.function function)

end Silmaril.Formats.Sqlite.DateTime
