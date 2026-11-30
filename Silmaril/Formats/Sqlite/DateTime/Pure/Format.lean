module

public import Silmaril.Formats.Sqlite.DateTime.Pure.Input

/-! SQLite's byte-oriented strftime and scalar output stages. -/

public section

namespace Silmaril.Formats.Sqlite.DateTime.Pure

open Silmaril.SQLite.Relational (SqlValue)
open Numeric.Gregorian (CivilDate)

structure Limits where
  functionArgs : Nat := 1000
  length : Nat := 1000000000
  deriving DecidableEq, Repr

/-- SQLite clamps the requested connection length limit to its compiled range. -/
def Limits.effectiveLength (limits : Limits) : Nat := min 1000000000 (max 30 limits.length)

def tooBig : EvalResult := .sqlError (.runtime 18 "string or blob too big")

/-- Store UTF-8 output using the SQL length limit, in bytes. -/
def textResult (limits : Limits) (bytes : ByteArray) : EvalResult :=
  if bytes.size > limits.effectiveLength then tooBig else .value (.text ⟨.utf8, bytes⟩)

/-- SQLite printf width counts the sign. It is a minimum width. -/
def padInt (width : Nat) (value : Int) : String :=
  let digits := toString value.natAbs
  let sign := if value < 0 then "-" else ""
  let padding := String.ofList (List.replicate (width - digits.length - sign.length) '0')
  sign ++ padding ++ digits

private def daysAfterJan01 (state : DateState) (jd : IJD) : Int :=
  let jan : DateState := { state with iJD := none, ymd := state.ymd.map (fun (date : CivilDate) => { date with month := 1, day := 1 }) }
  (jd - jan.computeJD.iJD.getD 0 + noonOffset).tdiv msPerDay

private structure FormatState where
  state : DateState
  jd : IJD
  date : CivilDate
  clock : HMS

private def zeroDate : CivilDate := ⟨0, 0, 0⟩
private def zeroClock : HMS := ⟨0, 0, Float.Model.ofNat 0⟩

private def formatState (state : DateState) : FormatState :=
  let ymd := state.computeYMD
  -- An omitted time-value can reach the formatter with an invalid iJD.
  -- After C resets the YMD cache, computeHMS still runs and computes the
  -- default iJD (2000-01-01 midnight) without making YMD valid again.
  let hmsInput := if state.error.isNone && ymd.error == some .invalidDate then
    { ymd with error := none }
  else ymd
  let state := hmsInput.computeHMS
  ⟨state, state.iJD.getD 0, state.ymd.getD zeroDate, state.hms.getD zeroClock⟩

/-- A conversion can request scratch capacity before appending its text.
SQLite performs that check for floating-point conversions even if the
rendered bytes would fit in the configured length limit. -/
private structure PrintPart where
  text : String
  reserve : Nat := 0

private def substitutions (x : FormatState) (code : UInt8) : Option (List PrintPart) := do
  let monday := ((x.jd + noonOffset).tdiv msPerDay).tmod 7
  let sunday := ((x.jd + 3 * noonOffset).tdiv msPerDay).tmod 7
  let ordinal := fun () => daysAfterJan01 x.state x.jd
  let iso := fun () =>
    let shifted := x.jd + (3 - monday) * msPerDay
    ({ x.state with ymd := none, iJD := some shifted } : DateState).computeYMD
  let h := x.clock.hour
  let h12 := if h > 12 then h - 12 else if h == 0 then 12 else h
  let seconds := x.clock.seconds.toInt64.toInt
  let lit := fun s => ({ text := s } : PrintPart)
  let num := fun width n => lit (padInt width n)
  let spacePad := fun (n : Int) =>
    if 0 ≤ n && n < 10 then [lit " ", num 0 n] else [num 0 n]
  let hhmm := fun () => [num 2 h, lit ":", num 2 x.clock.minute]
  let float := fun (text, reserve) => ({ text, reserve } : PrintPart)
  return ← match Char.ofNat code.toNat with
    | 'd' => some [num 2 x.date.day]
    | 'e' => some (spacePad x.date.day)
    | 'f' => some [float (Number.fixed3WithReserve (min x.clock.seconds
        (Float.Model.ofScientific 59999 (-3))) 6)]
    | 'F' => some [num 4 x.date.year, lit "-", num 2 x.date.month, lit "-", num 2 x.date.day]
    | 'G' => some [num 4 ((iso ()).ymd.getD zeroDate).year]
    | 'g' => some [num 2 (((iso ()).ymd.getD zeroDate).year.tmod 100)]
    | 'H' => some [num 2 h]
    | 'k' => some (spacePad h)
    | 'I' => some [num 2 h12]
    | 'l' => some (spacePad h12)
    | 'j' => some [num 3 (ordinal () + 1)]
    | 'J' => some [float (Number.generalWithReserve (julianDay x.jd) false)]
    | 'm' => some [num 2 x.date.month]
    | 'M' => some [num 2 x.clock.minute]
    | 'p' => some [lit (if h ≥ 12 then "PM" else "AM")]
    | 'P' => some [lit (if h ≥ 12 then "pm" else "am")]
    | 'R' => some (hhmm ())
    | 's' => some [if x.state.useSubsec then
        float (Number.fixed3WithReserve (unixSecondsSubsec x.jd) 0)
      else num 0 (unixSeconds x.jd)]
    | 'S' => some [num 2 seconds]
    | 'T' => some (hhmm () ++ [lit ":", num 2 seconds])
    | 'u' => some [num 0 (if sunday == 0 then 7 else sunday)]
    | 'w' => some [num 0 sunday]
    | 'U' => some [num 2 ((ordinal () - sunday + 7).tdiv 7)]
    | 'V' =>
      let iso := iso ()
      -- In the pinned non-asserting build, a range-error reset leaves iJD
      -- zero. The Jan01 copy can still compute the default 2000-01-01.
      let isoDay := match iso.iJD with
        | some jd => daysAfterJan01 iso jd
        | none => daysAfterJan01 {} 0
      some [num 2 (isoDay.tdiv 7 + 1)]
    | 'W' => some [num 2 ((ordinal () - monday + 7).tdiv 7)]
    | 'Y' => some [num 4 x.date.year]
    | '%' => some [lit "%"]
    | _ => none

private structure Accumulator where
  bytes : ByteArray := ByteArray.empty
  capacity : Nat := 0
  tooBig : Bool := false
  deriving Inhabited

private def reserve (acc : Accumulator) (limit extra : Nat) : Accumulator :=
  if acc.tooBig || acc.bytes.size + extra < acc.capacity then acc else
    let required := acc.bytes.size + extra + 1
    if required > limit then { acc with tooBig := true }
    else
      let requested := if required + acc.bytes.size ≤ limit then required + acc.bytes.size
        else required
      -- The direct amalgamation build stores the requested (8-byte
      -- rounded) size in its allocator header.
      { acc with capacity := (requested + 7) / 8 * 8 }

private def append (acc : Accumulator) (limit : Nat) (bytes : ByteArray)
    (scratch : Nat := 0) : Accumulator :=
  let acc := reserve acc limit (max bytes.size scratch)
  if acc.tooBig then acc else { acc with bytes := acc.bytes ++ bytes }

/-- Format the C-string prefix. An unknown or dangling directive returns NULL
even if a preceding append already hit the length limit. -/
def strftime (limits : Limits) (format : ByteArray) (state : DateState) : EvalResult := Id.run do
  let format := format.data
  let x := formatState state
  let mut acc : Accumulator := {}
  let mut literalStart := 0
  let mut inDirective := false
  let mut endPos := format.size
  for i in [:format.size] do
    let byte := format[i]!
    if byte == 0 then
      endPos := i
      break
    if inDirective then
      let some parts := substitutions x byte | return .value .null
      for part in parts do
        acc := append acc limits.effectiveLength part.text.toUTF8 part.reserve
      literalStart := i + 1
      inDirective := false
    else if byte == 37 then
      if literalStart < i then
        acc := append acc limits.effectiveLength ⟨format.extract literalStart i⟩
      inDirective := true
  if inDirective then return .value .null
  if literalStart < endPos then acc := append acc limits.effectiveLength ⟨format.extract literalStart endPos⟩
  return if acc.tooBig then tooBig else textResult limits acc.bytes

-- The direct civil renderers write '0' plus each signed C remainder.
-- A localtime reply can leave cached seconds below zero after an off-grid
-- iJD supplied a negative millisecond remainder.
private def civilDigit (value divisor : Int) : Char :=
  Char.ofNat ((48 + (value.tdiv divisor).tmod 10).toNat)

private def civilPair (value : Int) : List Char := [civilDigit value 10, civilDigit value 1]

private def civilTime (clock : HMS) (subsec : Bool) : String :=
  let hhmm := civilPair clock.hour ++ [':'] ++ civilPair clock.minute ++ [':']
  if subsec then
    let ms := secondsToMilliseconds clock.seconds
    String.ofList (hhmm ++ civilPair (ms.tdiv 1000) ++
      ['.', civilDigit ms 100, civilDigit ms 10, civilDigit ms 1])
  else String.ofList (hhmm ++ civilPair clock.seconds.toInt64.toInt)

private def civilText (function : Function) (state : DateState) : Option String :=
  match function with
  | .date => state.computeYMD.ymd.map formatDate
  | .time => state.computeHMS.hms.map (civilTime · state.useSubsec)
  | .datetime => do
    let state := state.computeYMD_HMS
    return formatDate (← state.ymd) ++ " " ++ civilTime (← state.hms) state.useSubsec
  | _ => none

/-- Output for the six variadic functions after date evaluation. The
format bytes are read only by strftime. Timediff uses `outputDifference`. -/
def output (limits : Limits) (function : Function) (format : ByteArray) (state : DateState) :
    EvalResult :=
  match function with
  | .date | .time | .datetime =>
    match civilText function state with
    | some text => textResult limits text.toUTF8
    | none => .value .null
  | .julianday => .value (state.iJD.elim .null fun jd => .ofRealBits (julianDay jd).toBits)
  | .unixepoch => .value (state.iJD.elim .null fun jd =>
      if state.useSubsec then .ofRealBits (unixSecondsSubsec jd).toBits
      else .integer (Int64.ofInt (unixSeconds jd)))
  | .strftime => strftime limits format state
  | .timediff => .unsupported (.function .timediff)

end Silmaril.Formats.Sqlite.DateTime.Pure
