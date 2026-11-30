module

public import Silmaril.Formats.Sqlite.DateTime.Pure.Input

/-! Deterministic transitions of SQLite's `parseModifier`, with explicit
handoff of the two time-zone operations. -/

public section

namespace Silmaril.Formats.Sqlite.DateTime.Pure

open Silmaril.SQLite.Relational (SqlValue)
open Numeric.Gregorian (CivilDate)

inductive ZoneModifier where
  | localtime
  | utc
  deriving DecidableEq, Repr

inductive ModifierStep where
  | state (value : DateState)
  | zone (operation : ZoneModifier) (input : DateState)
  deriving DecidableEq

/-- Install a new iJD while discarding the civil caches and pending offset.
Floor debt, the raw flag and provenance follow the source's cache clear. -/
@[expose] def shiftIJD (state : DateState) (delta : Int) : DateState :=
  { state.clearYMD_HMS_TZ with iJD := state.iJD.map (· + delta) }

/-- Add years and months to a cached date and normalize its month. -/
@[expose] def shiftCivilMonth (date : CivilDate) (years months : Int) : CivilDate :=
  let month : Int := (date.month : Int) - 1 + months
  ⟨date.year + years + month / 12, (month % 12).toNat + 1, date.day⟩

private def setShiftedDate (state : DateState) (date : CivilDate) : DateState :=
  { state with ymd := some date, iJD := none, nFloor := floorDays date }

private def epochMillis (r : Float.Model) : Float.Model :=
  r * Float.Model.ofNat 1000 + Float.Model.ofInt unixEpoch

private def installEpoch (state : DateState) (ms : Float.Model) : DateState :=
  { state.clearYMD_HMS_TZ with
    iJD := some (ms + Float.Model.ofScientific 5 (-1)).toInt64.toInt
    rawSeconds := none }

private def autoAdjust (state : DateState) : DateState :=
  match state.rawSeconds with
  | none => state
  | some r =>
    if state.iJD.isSome then { state with rawSeconds := none }
    else if Float.Model.ofInt (-210866760000) ≤ r && r ≤ Float.Model.ofNat 253402300799 then
      installEpoch state (epochMillis r)
    else state

-- In parseModifier, C cache computations consult validity bits and can
-- continue with isError set. The flag still controls the final isDate check.
private def computeJDForModifier (state : DateState) : DateState :=
  let computed := { state with error := none }.computeJD
  { computed with error := computed.error.or state.error }

private def computeYMDForModifier (state : DateState) : DateState :=
  let computed := { state with error := none }.computeYMD
  { computed with error := computed.error.or state.error }

private def computeYMD_HMSForModifier (state : DateState) : DateState :=
  let state := computeYMDForModifier state
  let computed := { state with error := none }.computeHMS
  -- If computeJD reset the object, C still fills HMS from the zeroed
  -- iJD slot. That slot remains invalid for the next computeJD call.
  let computed := if computed.error == some .invalidDate then
    { computed with hms := ({ iJD := some 0 } : DateState).computeHMS.hms }
    else computed
  { computed with error := computed.error.or state.error }

private def bound (state : DateState) (ending : Bool) (unit : String) : Stage DateState := do
  if unit != "day" && unit != "month" && unit != "year" then throw .null
  if state.iJD.isNone && state.ymd.isNone && state.hms.isNone then throw .null
  let state := computeYMDForModifier state
  -- C fills HMS even if computeYMD reset the object. The YMD edits below
  -- leave validYMD false when that cache is absent.
  let time : HMS := if ending then ⟨23, 59, Float.Model.ofScientific 59999 (-3)⟩
    else ⟨0, 0, Float.Model.ofNat 0⟩
  let state := { state with hms := some time, iJD := none, rawSeconds := none, tzMinutes := 0 }
  match unit with
  | "day" => return state
  | "year" =>
    return { state with ymd := state.ymd.map fun date =>
      if ending then { date with month := 12, day := 31 }
      else { date with month := 1, day := 1 } }
  | "month" =>
    let state := { state with ymd := state.ymd.map ({ · with day := 1 }) }
    if !ending then return state
    let state := match state.ymd with
      | some date => setShiftedDate state (shiftCivilMonth date 0 1)
      | none => { state with nFloor := 0 }
    -- SQLite computes the default date when validYMD is false, even with
    -- isError set. Preserve that flag for finish or a later zone effect.
    let computed := computeJDForModifier state
    return shiftIJD computed (-((computed.nFloor : Int) + 1) * msPerDay)
  | _ => throw .null

private def weekday (state : DateState) (input : List Char) : Stage DateState := do
  let some r := Number.parseDecimal input | throw .null
  if !(Float.Model.ofInt (-6) ≤ r && r ≤ Float.Model.ofNat 6) then throw .null
  let n := r.toInt64.toInt
  if !(r == Float.Model.ofInt n) then throw .null
  let fields := computeYMD_HMSForModifier state
  let state := computeJDForModifier { fields with iJD := none, tzMinutes := 0 }
  let some jd := state.iJD | return state
  let today := ((jd + 3 * noonOffset).tdiv msPerDay).tmod 7
  let target := (n.natAbs : Int)
  -- A cached civil date before the iJD grid can yield a negative remainder.
  -- SQLite only folds the distance when the current weekday exceeds the target.
  let distance := if today > target then target - today + 7 else target - today
  let distance := if distance != 0 && input.contains '-' then distance - 7 else distance
  return shiftIJD state (distance * msPerDay)

private structure UnitScale where
  limit : Nat
  seconds : Nat
  calendar : Int := 0

private def unitScale : String → Option UnitScale
  | "second" => some ⟨464269992787968, 1, 0⟩
  | "minute" => some ⟨7737900007424, 60, 0⟩
  | "hour" => some ⟨128969998336, 3600, 0⟩
  | "day" => some ⟨5373485, 86400, 0⟩
  | "month" => some ⟨176546, 2592000, 1⟩
  | "year" => some ⟨14713, 31536000, 12⟩
  | _ => none

private def addUnits (state : DateState) (r : Float.Model) (input : List Char) : Stage DateState := do
  let name := (input.dropWhile Internal.isSpace).map Char.toLower
  if name.length < 3 || name.length > 10 then throw .null
  let state := { computeJDForModifier state with nFloor := 0 }
  if state.error == some .nonfiniteSeconds then throw (.unsupported .nonfiniteFraction)
  let name := if name.getLast? == some 's' then name.dropLast else name
  let some unit := unitScale (String.ofList name) | throw .null
  let limit := Float.Model.ofNat unit.limit
  if !(-limit < r && r < limit) then throw .null
  let (state, fraction) :=
    if unit.calendar == 0 then (state, r) else
      let fields := computeYMD_HMSForModifier state
      let whole := r.toInt64.toInt
      let state := match fields.ymd with
        | some date => setShiftedDate fields
          (if unit.calendar == 1 then shiftCivilMonth date 0 whole
           else { date with year := date.year + whole })
        | none => fields
      (state, r - Float.Model.ofInt whole)
  let half := Float.Model.ofScientific 5 (-1)
  let rounder := if r < Float.Model.ofNat 0 then -half else half
  let delta := (fraction * Float.Model.ofNat 1000 * Float.Model.ofNat unit.seconds + rounder)
    |>.toInt64.toInt
  return shiftIJD (computeJDForModifier state) delta

private def addClock (state : DateState) (direction : Int) (input : List Char) : Stage DateState := do
  let some clock := Internal.parseHMS input | throw .null
  let clock := clock.computeJD
  if clock.error == some .nonfiniteSeconds then throw (.unsupported .nonfiniteFraction)
  let some jd := clock.iJD | throw .null
  return shiftIJD (computeJDForModifier state) (direction * (jd - noonOffset).tmod msPerDay)

private def addCalendar (state : DateState) (direction : Int) (width : Nat)
    (input : List Char) : Stage DateState := do
  let some (year, rest) := Internal.digits width 0 14712 input
    | throw .null
  let some (month, rest) := (Internal.consume '-' rest).bind (Internal.digits 2 0 11)
    | throw .null
  let some (day, rest) := (Internal.consume '-' rest).bind (Internal.digits 2 0 30)
    | throw .null
  let state := computeYMD_HMSForModifier state
  let state := match state.ymd with
    | some date => setShiftedDate state (shiftCivilMonth date (direction * year) (direction * month))
    | none => { state with iJD := none, nFloor := 0 }
  let state := computeJDForModifier state
  if state.error == some .nonfiniteSeconds then throw (.unsupported .nonfiniteFraction)
  -- The date-only branch leaves the timezone slot alone. In admitted computed
  -- states, computeJD has already cleared it if it was nonzero.
  let state := { state with
    iJD := state.iJD.map (· + direction * day * msPerDay), hms := none, ymd := none }
  match rest with
  | [] => return state
  | sep :: clock =>
    if !Internal.isSpace sep then throw .null
    addClock state direction clock

private def numericPrefixLength (input : List Char) : Nat := Id.run do
  let unsigned := input.drop 1
  let mut index := 1
  for c in unsigned do
    if c == ':' || Internal.isSpace c then break
    if c == '-' && (index == 5 || index == 6) &&
        (Internal.digits (index - 1) 0 14712 unsigned).isSome then break
    index := index + 1
  return index

private def numericModifier (state : DateState) (input : List Char) : Stage DateState := do
  let index := numericPrefixLength input
  let some r := Number.parseDecimal (input.take index) | throw .null
  let signChar := input.head?
  let direction : Int := if signChar == some '-' then -1 else 1
  match input.drop index with
  | '-' :: _ =>
    if signChar == some '+' || signChar == some '-' then
      addCalendar state direction (index - 1) (input.drop 1)
    else throw .null
  | ':' :: _ => addClock state direction (Internal.dropSign input)
  | rest => addUnits state r rest

private def deterministic (index : Nat) (state : DateState) (input : List Char)
    (name : String) : Stage DateState := do
  match name with
  | "auto" => if index == 1 then return autoAdjust state else throw .null
  | "julianday" =>
    if index == 1 && state.iJD.isSome && state.rawSeconds.isSome then
      return { state with rawSeconds := none }
    throw .null
  | "unixepoch" =>
    let some r := state.rawSeconds | throw .null
    let ms := epochMillis r
    if index == 1 && Float.Model.ofNat 0 ≤ ms && ms < Float.Model.ofInt (maxIJD + 1) then
      return installEpoch state ms
    throw .null
  | "floor" =>
    let state := computeJDForModifier state
    return shiftIJD state (-(state.nFloor : Int) * msPerDay)
  | "ceiling" => return { (shiftIJD (computeJDForModifier state) 0) with nFloor := 0 }
  | "subsec" | "subsecond" => return { state with useSubsec := true }
  | _ =>
    if name.startsWith "start of " then bound state false (String.ofList (name.toList.drop 9))
    else if name.startsWith "end of " then bound state true (String.ofList (name.toList.drop 7))
    else if name.startsWith "weekday " then weekday state (input.drop 8)
    else if input.head?.any (fun c => c.isDigit || c == '+' || c == '-') then numericModifier state input
    else throw .null

/-- Apply one modifier at its one-based SQL position after the time-value.
Zone delegation precedes any provenance shortcut so Effects can check purity. -/
def applyModifier (index : Nat) (value : SqlValue) (state : DateState) : Stage ModifierStep := do
  let some bytes := materializeText value | throw .null
  let input := Internal.cString bytes
  let name := String.ofList (input.map Char.toLower)
  if name == "localtime" then return .zone .localtime state
  if name == "utc" then return .zone .utc state
  let state ← deterministic index state input name
  if state.error == some .nonfiniteSeconds then throw (.unsupported .nonfiniteFraction)
  -- Repeated fixed-unit shifts can exceed the C i64 even when each step's
  -- float-to-integer conversion is in range.
  if state.iJD.any (fun jd => jd < -9223372036854775808 || jd > 9223372036854775807) then
    throw (.unsupported .modifiers)
  return .state state

end Silmaril.Formats.Sqlite.DateTime.Pure
