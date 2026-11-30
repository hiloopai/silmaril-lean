module

import Silmaril.Formats.Sqlite.DateTime.Effects.SQL.Defs
meta import Silmaril.Formats.Sqlite.DateTime.Effects.SQL.Defs

/-! Ordered SQL-level checks with the fixed-context native oracle's replies. -/

namespace Silmaril.Formats.Sqlite.DateTime.Effects.SQL

open Silmaril.SQLite.Relational (SqlValue)
open Interaction

private def text (s : String) : SqlValue := .text (.utf8 s)
private def context : Context := ⟨{}, .ordinary, ⟨2, true⟩, .statement,
  ⟨.localtimeR, true, false, .alternate⟩⟩

private def clockAndZone (failOn : Nat) (sample : Option IJD := none) : Handler (Nat × Nat) :=
  fun (times, probes) request =>
    match request with
    | .currentTimeInt64 =>
      let times := times + 1
      let jd := sample.getD (unixEpoch + 1000 * times + 123)
      some (.ok (Int64.ofInt jd), (times, probes))
    | .localtime (.alternate false) second =>
      let probes := probes + 1
      let offset := if (second.tdiv 86400).tmod 2 != 0 then 1800 else -1800
      let tm := if probes == failOn || second == 959609760 then none
        else some (BrokenDown.ofUnixSecond (second + offset))
      some (tm, (times, probes))
    | _ => none

private def observe (f : Function) (args : List SqlValue) (ctx := context)
    (failOn := 0) (cache := ClockCache.beginStep) (sample : Option IJD := none) :
    Option (List Request × EvalResult × ClockCache) :=
  (Interaction.run (clockAndZone failOn sample) (eval ctx cache f args) (0, 0)).map
    fun (trace, (result, cache), _) => (trace.map (·.request), result, cache)

private def result (s : String) : EvalResult := .value (text s)
private def oneClock := (⟨unixEpoch + 1123⟩ : ClockCache)
private def alternate (second : Int) := Request.localtime (.alternate false) second

-- Argument admission and short circuits precede the host effects. Strftime
-- checks its directive only after the date arguments have been processed.
#guard observe .datetime [text "not a date", text "localtime"] =
  some ([], .value .null, .beginStep)
#guard observe .datetime [.null, text "localtime"] =
  some ([], .value .null, .beginStep)
#guard observe .timediff [text "now"] =
  some ([], .sqlError (.wrongArity .timediff 1), .beginStep)
#guard observe .timediff [.null, text "now"] =
  some ([], .value .null, .beginStep)
#guard observe .strftime [] = some ([], .value .null, .beginStep)
#guard observe .strftime [.null, text "now", text "localtime"] =
  some ([], .value .null, .beginStep)
#guard observe .strftime [text "%Q", text "subsec"] =
  some ([.currentTimeInt64], .value .null, oneClock)
#guard observe .datetime [text "now", text "bad modifier", text "localtime"] =
  some ([.currentTimeInt64], .value .null, oneClock)
#guard observe .datetime [text "2000-05-29 14:16:00", text "localtime", text "bad modifier"] =
  some ([alternate 959609760], .sqlError localtimeUnavailable, .beginStep)

-- Omitted and explicit clock paths, all current-keyword registrations, and
-- a cache shared between two argument evaluations in timediff.
#guard observe .datetime [] =
  some ([.currentTimeInt64], result "1970-01-01 00:00:01", oneClock)
#guard observe .unixepoch [text "now", text "subsec"] =
  some ([.currentTimeInt64], .value (.ofRealBits 0x3ff1f7ced916872b), oneClock)
#guard observe .strftime [text "%s", text "subsecond"] =
  some ([.currentTimeInt64], result "1.123", oneClock)
#guard observe .timediff [text "now", text "now"] =
  some ([.currentTimeInt64], result "+0000-00-00 00:00:00.000", oneClock)
#guard observe .datetime [] (cache := ⟨maxIJD + 1⟩) =
  some ([], result "0000-00-00 00:00:00", ⟨maxIJD + 1⟩)
#guard observe .datetime [text "now"] (cache := ⟨maxIJD + 1⟩) =
  some ([], .value .null, ⟨maxIJD + 1⟩)
#guard observe .datetime [] (cache := ⟨-1⟩) =
  some ([], .value .null, ⟨-1⟩)

-- The C formatter uses the reset civil fields and the recomputed Julian
-- coordinate even at INT64_MAX. The explicit now operand still finishes
-- with a range check. Exercise all 27 documented directive spellings.
private def formats :=
  "%d|%e|%f|%F|%G|%g|%H|%k|%I|%l|%j|%J|%m|%M|%p|%P|%R|%s|%S|%T|%u|%w|%U|%V|%W|%Y|%%"

private def resetOutput :=
  "00| 0|00.000|0000-00-00|1999|99|00| 0|12|12|001|2451544.5|00|00|AM|am|" ++
    "00:00|946684800|00|00:00:00|6|6|00|52|00|0000|%"

private def maxInt64 : IJD := 9223372036854775807

#guard observe .strftime [text formats] (sample := some (maxIJD + 1)) =
  some ([.currentTimeInt64], result resetOutput, ⟨maxIJD + 1⟩)
#guard observe .strftime [text formats] (sample := some maxInt64) =
  some ([.currentTimeInt64], result resetOutput, ⟨maxInt64⟩)
#guard observe .strftime [text formats, text "now"] (sample := some maxInt64) =
  some ([.currentTimeInt64], .value .null, ⟨maxInt64⟩)
#guard observe .strftime [text "%F %T %f"] (sample := some maxIJD) =
  some ([.currentTimeInt64], result "9999-12-31 23:59:59 59.999", ⟨maxIJD⟩)
#guard observe .strftime [text ""] (sample := some maxInt64) =
  some ([.currentTimeInt64], result "", ⟨maxInt64⟩)
#guard observe .strftime [text "literal %%"] (sample := some maxInt64) =
  some ([.currentTimeInt64], result "literal %", ⟨maxInt64⟩)
#guard observe .strftime [text "%Q%j"] (sample := some maxInt64) =
  some ([.currentTimeInt64], .value .null, ⟨maxInt64⟩)
#guard observe .strftime [text "%j%"] (sample := some maxInt64) =
  some ([.currentTimeInt64], .value .null, ⟨maxInt64⟩)
#guard observe .strftime [text "%F\x00%j"] (sample := some maxInt64) =
  some ([.currentTimeInt64], result "0000-00-00", ⟨maxInt64⟩)
#guard observe .strftime [text "%J%J%J%J"] { context with limits.length := 30 }
    (sample := some maxInt64) =
  some ([.currentTimeInt64], .sqlError (.runtime 18 "string or blob too big"), ⟨maxInt64⟩)
#guard observe .strftime [text "%J%J%J%J%Q"] { context with limits.length := 30 }
    (sample := some maxInt64) =
  some ([.currentTimeInt64], .value .null, ⟨maxInt64⟩)

private def compareKeywords : Interaction (List EvalResult × ClockCache) := do
  let (date, cache) ← evalCurrentKeyword context .beginStep .currentDate
  let (time, cache) ← evalCurrentKeyword context cache .currentTime
  let (timestamp, cache) ← evalCurrentKeyword context cache .currentTimestamp
  return ([date, time, timestamp], cache)

#guard ((Interaction.run (clockAndZone 0) compareKeywords (0, 0)).map
  (fun (trace, (outputs, cache), count) => (trace.map (·.request), outputs, cache, count))) =
  some ([.currentTimeInt64],
    [result "1970-01-01", result "00:00:01", result "1970-01-01 00:00:01"], oneClock, (1, 0))

private def twoSteps : Interaction (EvalResult × EvalResult) := do
  let (first, _) ← eval context .beginStep .time [text "subsec"]
  let (second, _) ← eval context .beginStep .time [text "subsec"]
  return (first, second)

#guard ((Interaction.run (clockAndZone 0) twoSteps (0, 0)).map
  (fun (trace, outputs, _) => (trace.map (·.request), outputs))) =
  some ([.currentTimeInt64, .currentTimeInt64], (result "00:00:01.123", result "00:00:02.123"))
#guard observe .time [text "now"]
    { context with clockScope := .stat4WithoutVdbe, purity := .checkConstraint } =
  some ([.currentTimeInt64], result "00:00:01", .beginStep)

-- The clock precedes all modifiers. The cached provenance may elide a
-- request, while a subsequent ordinary modifier still runs.
#guard observe .datetime [text "subsec", text "localtime", text "localtime", text "+1 minute"] =
  some ([.currentTimeInt64, alternate 1], result "1969-12-31 23:31:01.123", oneClock)
#guard observe .datetime [text "2000-10-29 12:30:00.123", text "subsec", text "utc"] =
  some ([alternate 972822600, alternate 972820800], result "2000-10-29 12:00:00", .beginStep)
#guard observe .datetime [text "2000-10-29 12:30:00.123", text "utc", text "subsec"] =
  some ([alternate 972822600, alternate 972820800], result "2000-10-29 12:00:00.123", .beginStep)
#guard observe .datetime [text "2000-10-29 12:00:00-00:00", text "utc"] =
  some ([], result "2000-10-29 12:00:00", .beginStep)

private def gap := [alternate 972778200, alternate 972776400,
  alternate 972780000, alternate 972776400]
#guard observe .datetime [text "2000-10-29 00:10:00", text "utc"] =
  some (gap, result "2000-10-28 23:40:00", .beginStep)
#guard observe .datetime [text "2000-10-29 00:10:00", text "utc"] (failOn := 4) =
  some (gap, .sqlError localtimeUnavailable, .beginStep)
#guard observe .datetime [text "2022-02-11 00:15:00", text "utc"] =
  some ([alternate 1644538500, alternate 1644540300], result "2022-02-11 00:45:00", .beginStep)

-- Purity is checked before even a known-UTC no-op. An omitted build falls
-- through to SQL NULL without evaluating the dynamic guard.
#guard observe .date [text "now"] { context with purity := .checkConstraint } =
  some ([], .sqlError (.runtime 1 "non-deterministic use of date() in a CHECK constraint"), .beginStep)
#guard observe .datetime [text "2000-10-29 12:00:00Z", text "utc"]
    { context with purity := .index } =
  some ([], .sqlError (.runtime 1 "non-deterministic use of datetime() in an index"), .beginStep)
#guard observe .datetime [text "2000-10-29 12:00:00Z", text "utc"]
    { context with purity := .index, localtime.build := .omitted } =
  some ([], .value .null, .beginStep)

end Silmaril.Formats.Sqlite.DateTime.Effects.SQL
