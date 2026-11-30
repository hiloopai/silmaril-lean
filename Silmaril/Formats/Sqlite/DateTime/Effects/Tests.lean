module

import Silmaril.Formats.Sqlite.DateTime.Effects.Defs
meta import Silmaril.Formats.Sqlite.DateTime.Effects.Defs

/-! Executable seam checks. The parity provider and matched C cases are
described in `docs/projects/sqlite-datetime-effects.md`. -/

namespace Silmaril.Formats.Sqlite.DateTime.Effects

open Numeric.Gregorian (CivilDate)
open Interaction

private def profile : LocaltimeProfile := ⟨.localtimeR, true, false, .alternate⟩
private def vfs : VfsClock := ⟨2, true⟩

private def script : Handler (List Event)
  | [], _ => none
  | event :: events, request =>
    if h : event.request = request then some (h ▸ event.reply, events) else none

private def tmAt (second : Int) : BrokenDown :=
  let date := CivilDate.ofEpochDay (second / 86400)
  let within := second % 86400
  ⟨date.year - 1900, date.month - 1, date.day, within / 3600, (within / 60) % 60, within % 60⟩

private def parity (failOn : Nat) : Handler Nat := fun count request =>
  match request with
  | .localtime (.alternate _) second =>
    let count := count + 1
    let offset := if (second.tdiv 86400).tmod 2 != 0 then 1800 else -1800
    let reply := if count == failOn || second == 959609760 then none else some (tmAt (second + offset))
    some (reply, count)
  | .localtime (.staticBuffer _) _ => some (none, count)
  | .localtime .localtimeR second => some (some (tmAt second), count)
  | _ => none

private def parsed (s : String) : DateState := (parseFixedText s).getD {}
private def zone (modifier : ZoneModifier) (s : String) (subsec := false) :
    Interaction Transition :=
  zoneStep profile .ordinary "datetime" modifier { parsed s with useSubsec := subsec }

private def render (state : DateState) : EvalResult :=
  match state.finish 2 with
  | .ok checked =>
    .value ((renderCivil .datetime checked).elim .null (.text ∘ .utf8))
  | .error .invalidDate => .value .null
  | .error .nonfiniteSeconds => .unsupported .nonfiniteFraction

private def result (s : String) : EvalResult := .value (.text (.utf8 s))

private def observeZone (program : Interaction Transition) (failOn := 0) :
    Option (List Request × EvalResult) :=
  (run (parity failOn) program 0).map fun (trace, transition, _) =>
    (trace.map (·.request), transition.eval render)

private def queries (seconds : List Int) : List Request :=
  seconds.map (Request.localtime (.alternate false))

-- Direct inclusive millisecond endpoints, equivalent-year signed remainder,
-- and year restoration across a returned year boundary.
#guard directRange unixEpoch
#guard !directRange (unixEpoch - 1)
#guard directRange lastDirectIJD
#guard !directRange (lastDirectIJD + 1)
#guard equivalentYear (-1) = 1999
#guard equivalentYear (-4713) = 1999
#guard localtimeInput ((parsed "-0001-01-01").computeJD) = ⟨915148800, 2000⟩
#guard observeZone (zone .localtime "1969-12-31 23:59:59.999" true) =
  some (queries [1009843199], result "1970-01-01 00:29:59.999")
#guard observeZone (zone .localtime "1970-01-01") =
  some (queries [0], result "1969-12-31 23:30:00")
#guard observeZone (zone .localtime "2038-01-18 00:00:00") =
  some (queries [2147385600], result "2038-01-17 23:30:00")
#guard observeZone (zone .localtime "2038-01-18 00:00:00.001" true) =
  some (queries [1011312000], result "2038-01-18 00:30:00.001")
#guard observeZone (zone .localtime "1800-10-29 12:00:00.123" true) =
  some (queries [972820800], result "1800-10-29 12:30:00.123")
#guard observeZone (zone .localtime "3000-10-30 12:00:00") =
  some (queries [972907200], result "3000-10-30 11:30:00")

-- Gap oscillation exhausts four probes. The last probe repeats the second
-- query, and the stateful provider can fail on only that occurrence.
private def gapQueries := queries [972778200, 972776400, 972780000, 972776400]
#guard observeZone (zone .utc "2000-10-29 00:10:00") =
  some (gapQueries, result "2000-10-28 23:40:00")
#guard observeZone (zone .utc "2000-10-29 00:10:00") 4 =
  some (gapQueries, .sqlError localtimeUnavailable)

-- In the fold the script offers two preimages and SQLite follows its
-- initial-guess path. This also exercises the opposite-signed correction.
#guard observeZone (zone .localtime "2022-02-10 23:45:00") =
  some (queries [1644536700], result "2022-02-11 00:15:00")
#guard observeZone (zone .localtime "2022-02-11 00:45:00") =
  some (queries [1644540300], result "2022-02-11 00:15:00")
#guard observeZone (zone .utc "2022-02-11 00:15:00") =
  some (queries [1644538500, 1644540300], result "2022-02-11 00:45:00")
#guard observeZone (zone .utc "2000-10-29 12:30:00" true) =
  some (queries [972822600, 972820800], result "2000-10-29 12:00:00")
#guard observeZone (zone .utc "2000-10-29 12:00:00-00:00") =
  some ([], result "2000-10-29 12:00:00")
#guard observeZone (zone .localtime "2000-05-29 14:16:00") =
  some (queries [959609760], .sqlError localtimeUnavailable)
#guard observeZone (zone .utc "2000-05-29 14:16:00") =
  some (queries [959609760], .sqlError localtimeUnavailable)

private def initial : DateState := { iJD := some unixEpoch }
private def reentrant : LocaltimeProfile := {profile with fault := .off}
private def observeWith (p : LocaltimeProfile) (purity : Purity) (state : DateState) :=
  observeZone (zoneStep p purity "datetime" .localtime state)

#guard observeWith reentrant .ordinary initial =
  some ([.localtime .localtimeR 0], result "1970-01-01 00:00:00")
#guard observeWith {reentrant with untestable := true, fault := .fail} .ordinary initial =
  some ([.localtime .localtimeR 0], result "1970-01-01 00:00:00")
#guard observeWith {profile with build := .staticBuffer} .ordinary initial =
  some ([.localtime (.staticBuffer true) 0, .localtime (.alternate true) 0],
    result "1969-12-31 23:30:00")
#guard observeWith {profile with fault := .fail} .ordinary initial =
  some ([], .sqlError localtimeUnavailable)
#guard observeWith {profile with build := .omitted} .checkConstraint initial =
  some ([], .value .null)
#guard observeWith profile .generatedColumn {initial with isLocal := true} =
  some ([], .sqlError (.runtime 1 "non-deterministic use of datetime() in a generated column"))
#guard observeWith reentrant .ordinary { iJD := some (maxIJD + 1) } =
  some ([.localtime .localtimeR 946684800], result "0000-01-01 00:00:00")
#guard LocaltimeBuild.select false true true true = .localtimeR
#guard LocaltimeBuild.select false false false true = .localtimeS

-- Open interpretation without an available first reply, compared with the
-- explicit failing reply that generates an ordered event and SQL error.
#guard (run script (zone .localtime "1970-01-01") []).isNone
#guard ((run script (zone .localtime "1970-01-01")
  [⟨.localtime (.alternate false) 0, none⟩]).map (fun (_, r, _) => r)) =
  some (.error localtimeUnavailable)

private def setNow (cache : ClockCache) (clock := vfs) (scope := ClockScope.statement) :=
  setCurrent .ordinary "datetime" clock scope cache {}

private def twoReads (vfs : VfsClock) (scope : ClockScope) :
    Interaction (Transition × Transition × ClockCache) := do
  let (first, cache) ← setNow .beginStep vfs scope
  let (second, cache) ← setNow cache vfs scope
  return (first, second, cache)

private def epochReading : Event :=
  ⟨.currentTimeInt64, .ok (Int64.ofInt (unixEpoch + 1123))⟩

private def clockObservation (events : List Event) (clock := vfs) (scope := ClockScope.statement) :
    Option (List Request × Bool × Bool × IJD × Nat) :=
  (run script (twoReads clock scope) events).map fun (trace, (first, second, cache), rest) =>
    (trace.map (·.request), first == .reject, second == .reject, cache.reading, rest.length)

#guard clockObservation [epochReading, epochReading] =
  some ([.currentTimeInt64], false, false, unixEpoch + 1123, 1)
#guard clockObservation [⟨.currentTimeInt64, .ok (-1)⟩, epochReading] =
  some ([.currentTimeInt64], true, true, -1, 1)
#guard clockObservation [⟨.currentTimeInt64, .ok 0⟩, epochReading] =
  some ([.currentTimeInt64, .currentTimeInt64], true, false, unixEpoch + 1123, 0)
#guard clockObservation [⟨.currentTimeInt64, .error 10 (by decide)⟩, epochReading] =
  some ([.currentTimeInt64, .currentTimeInt64], true, false, unixEpoch + 1123, 0)
#guard clockObservation [epochReading, epochReading] vfs .stat4WithoutVdbe =
  some ([.currentTimeInt64, .currentTimeInt64], false, false, 0, 0)

private def legacy : LegacyDay :=
  ⟨Float.Model.ofScientific 24405875 (-1) +
      Float.Model.ofScientific 112375 (-2) / Float.Model.ofNat 86400000, by decide +kernel⟩

#guard legacyMilliseconds legacy = unixEpoch + 1123
#guard clockObservation [⟨.currentTime, .error 10 (by decide)⟩, ⟨.currentTime, .ok legacy⟩]
  ⟨2, false⟩ = some ([.currentTime, .currentTime], true, false, unixEpoch + 1123, 0)
#guard clockObservation [⟨.currentTime, .ok legacy⟩] ⟨1, true⟩ =
  some ([.currentTime], false, false, unixEpoch + 1123, 0)

end Silmaril.Formats.Sqlite.DateTime.Effects
