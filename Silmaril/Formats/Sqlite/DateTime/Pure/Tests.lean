module

import Silmaril.Formats.Sqlite.DateTime.Pure.Thms
meta import Silmaril.Formats.Sqlite.DateTime.Pure.Defs

namespace Silmaril.Formats.Sqlite.DateTime.Pure

open Silmaril.SQLite.Relational (SqlValue)

private def text (s : String) : SqlValue := .text (.utf8 s)

-- The Effects handoff observes omitted input, NULL and clock requests separately.
#guard parseInitial none = .ok (.current .omitted)
#guard parseInitial (some .null) = .error .null
#guard parseInitial (some (text "NoW")) = .ok (.current .now)
#guard parseInitial (some (text "SuBsEcOnD")) = .ok (.current .subsec)
#guard parseInitial (some (text "now ")) = .error .null
#guard supplyCurrent .now none = .error .null
#guard supplyCurrent .now (some 0) = .error .null
#guard supplyCurrent .subsec (some unixEpoch) =
  .ok { iJD := some unixEpoch, isUtc := true, useSubsec := true }

private def utcState : DateState := { iJD := some unixEpoch, isUtc := true }
private def localState : DateState :=
  { iJD := some unixEpoch, isLocal := true, useSubsec := true, nFloor := 2 }

#guard applyModifier 1 (text "UTC") utcState = .ok (.zone .utc utcState)
#guard applyModifier 2 (text "localtime") localState = .ok (.zone .localtime localState)
#guard eval {} .strftime [text "%Q", text "now"] = .unsupported .currentTime
#guard eval {} .strftime [.null, text "now"] = .value .null
#guard eval {} .timediff [.null, text "now"] = .value .null
#guard eval {} .timediff [text "now", .null] = .unsupported .currentTime
#guard eval {} .date [text "invalid", text "localtime"] = .value .null
#guard eval {} .date [text "2000-01-01", text "invalid", text "localtime"] = .value .null
#guard eval {} .date [text "2000-01-01", text "utc"] = .unsupported .modifiers
#guard admit { functionArgs := 1 } .timediff 3 = .error (.tooManyArguments .timediff 3)
#guard admit {} .timediff 3 = .error (.wrongArity .timediff 3)

-- The modifier stage retains SQLite's error flag alongside later cache writes.
private def belowGrid : DateState := { iJD := some (-msPerDay) }
private def aboveGrid : DateState := { iJD := some (maxIJD + 1) }
private def reset : DateState := { error := some .invalidDate }
private def startAfterReset : DateState :=
  { reset with hms := some ⟨0, 0, Float.Model.ofNat 0⟩ }
private def endAfterReset : DateState :=
  { reset with hms := some ⟨23, 59, Float.Model.ofScientific 59999 (-3)⟩ }

private def boundaries : List (String × DateState × String) :=
  [("start of day", startAfterReset, "2024-02-17 00:00:00.000"),
   ("start of month", startAfterReset, "2024-02-01 00:00:00.000"),
   ("start of year", startAfterReset, "2024-01-01 00:00:00.000"),
   ("end of day", endAfterReset, "2024-02-17 23:59:59.999"),
   ("end of month", { reset with iJD := some (unixEpoch + 946684799999) },
      "2024-02-29 23:59:59.999"),
   ("end of year", endAfterReset, "2024-12-31 23:59:59.999")]

#guard boundaries.all fun (name, expected, _) =>
  [belowGrid, aboveGrid].all fun state =>
    applyModifier 2 (text name) state == .ok (.state expected)
#guard boundaries.all fun (name, _, ordinary) =>
  eval {} .datetime [text "2024-02-17 12:34:56.789", text name, text "subsec"] ==
    .value (text ordinary)
#guard boundaries.all fun (name, _, _) =>
  eval {} .datetime [.integer 0, text "-1 day", text name] == .value .null &&
  eval {} .datetime [text "9999-12-31 23:59:59.999", text "+0.001 seconds", text name] ==
    .value .null &&
  eval {} .datetime [text "2000-01-01", text "+10000 years", text name, text "localtime"] ==
    .value .null
#guard (parseFixedText "9999-12-01 12:00").any fun state =>
  applyModifier 1 (text "end of month") state == .ok (.state reset)
#guard eval {} .datetime [text "9999-12-01 12:00", text "end of month"] = .value .null

#guard applyModifier 2 (text "weekday +1") belowGrid =
  .ok (.state { reset with iJD := some (unixEpoch + 946857600000) })
-- A cached civil date below the grid reaches weekday with a signed remainder.
-- Moving forwards can bring the result into range without a zone operation.
#guard eval {} .datetime [text "-4713-11-20", text "weekday 6"] =
  .value (text "-4713-11-29 00:00:00")
#guard eval {} .datetime [text "-4713-11-20", text "weekday -6"] = .value .null
#guard ["weekday -6", "weekday 6e-0"].all fun modifier =>
  eval {} .datetime [text "-4713-11-20", text modifier, text "+400 days"] ==
    .value (text "-4712-12-26 00:00:00")
#guard eval {} .datetime [text "2024-02-17", text "weekday -6"] =
  .value (text "2024-02-17 00:00:00")

#guard (parseFixedText "2000-01-01").any (fun state =>
  applyModifier 1 (text "+10000 years") state == .ok (.state reset))
#guard applyModifier 2 (text "+1 day") reset =
  .ok (.state { reset with iJD := some (unixEpoch + 946771200000) })
#guard ["floor", "ceiling"].all fun name =>
  applyModifier 3 (text name) endAfterReset ==
    .ok (.state { reset with iJD := some (unixEpoch + 946771199999) })
#guard [("+01:00", 946688400000), ("+0001-00-00", 978307200000),
   ("+0001-00-00 01:02:03.004", 978310923004)].all fun (name, ms) =>
  applyModifier 2 (text name) reset ==
    .ok (.state { reset with iJD := some (unixEpoch + ms) })
private def rawOutOfRange : DateState := setRawDateNumber (Float.Model.ofInt (-1))

#guard [("weekday +1", 946900800000), ("+0001-00-00", 946728000000),
   ("+0001-00-00 01:02:03.004", 946731723004)].all fun (name, ms) =>
  applyModifier 1 (text name) rawOutOfRange ==
    .ok (.state { reset with iJD := some (unixEpoch + ms) })
#guard applyModifier 3 (text "localtime") endAfterReset = .ok (.zone .localtime endAfterReset)
#guard finish 3 endAfterReset = .error .null

-- The callback keeps the original signed iJD remainder in the HMS cache.
-- The direct civil outputs and the SQLite printf directives observe it differently.
private def signedZoneOutput (fn : Function) (ms : Int) (subsec : Bool := true)
    (format : String := "") : EvalResult :=
  let seconds := Float.Model.ofInt ms * Float.Model.ofScientific 1 (-3)
  let state : DateState := {
    ymd := some ⟨0, 1, 1⟩
    hms := some ⟨0, 0, seconds⟩
    isLocal := true
    useSubsec := subsec }
  match finish 5 state with
  | .ok state => output {} fn format.toUTF8 state
  | .error _ => .value .null

#guard signedZoneOutput .datetime (-999) = .value (text "0000-01-01 00:00:00.''(")
#guard signedZoneOutput .datetime (-996) = .value (text "0000-01-01 00:00:00.''+")
#guard signedZoneOutput .time (-999) = .value (text "00:00:00.''(")
#guard signedZoneOutput .time (-996) = .value (text "00:00:00.''+")
#guard signedZoneOutput .datetime (-1) = .value (text "0000-01-01 00:00:00.000")
#guard signedZoneOutput .datetime (-999) false = .value (text "0000-01-01 00:00:00")
#guard signedZoneOutput .strftime (-999) true "%f|%S|%T|%s" =
  .value (text "-0.999|00|00:00:00|-62167219200.998")

-- The two raw fields coexist on the overlapping Unix/JD input range.
private def numeric : DateState := setRawDateNumber (Float.Model.ofNat 1)
#guard numeric.rawSeconds = some (Float.Model.ofNat 1)
#guard numeric.iJD = some msPerDay
#guard applyModifier 1 (text "auto") numeric = .ok (.state { numeric with rawSeconds := none })
#guard applyModifier 1 (text "julianday") numeric = .ok (.state { numeric with rawSeconds := none })
#guard applyModifier 2 (text "julianday") numeric = .error .null
#guard applyModifier 1 (text "unixepoch") numeric = .ok (.state { iJD := some (unixEpoch + 1000) })

-- A NaN seconds field reaches an undefined float-to-integer cast in C.
private def extremeFraction : String := "00:00:00." ++ String.ofList (List.replicate 310 '9')
#guard eval {} .time [text extremeFraction] = .unsupported .nonfiniteFraction
#guard eval {} .time [text extremeFraction, text "start of day"] = .value (text "00:00:00")
#guard eval {} .time [text extremeFraction, .null] = .value .null
#guard eval {} .time [text extremeFraction, text "0 ms"] = .value .null
#guard eval {} .time [text extremeFraction, text "0 invalid"] = .unsupported .nonfiniteFraction
#guard eval {} .time [text "00:00", text ("+" ++ extremeFraction)] = .unsupported .nonfiniteFraction
#guard eval {} .time [text ("24:00:00." ++ String.ofList (List.replicate 310 '9'))] = .value .null

private def cancelLargeShifts (count : Nat) : EvalResult :=
  eval {} .date ([text "2000-01-01"] ++
    List.replicate count (text "400000000000000 seconds") ++
    List.replicate count (text "-400000000000000 seconds"))

#guard cancelLargeShifts 20 = .value (text "2000-01-01")
#guard cancelLargeShifts 24 = .unsupported .modifiers

private def replays (target source : SqlValue) : Bool :=
  match eval {} .timediff [target, source] with
  | .value (.text offset) =>
    let expected := eval {} .julianday [target]
    expected != .value .null && eval {} .julianday [source, .text offset] = expected
  | _ => false

-- Reapply SQLite's actual text through the modifier parser at millisecond precision.
#guard replays (text "2024-03-01 00:00:00.001") (text "2023-01-31 23:59:59.999")
#guard replays (text "2023-01-31 23:59:59.999") (text "2024-03-01 00:00:00.001")
#guard replays (text "2024-02-29") (text "2023-03-31")
#guard replays (text "2023-03-31") (text "2024-02-29")
#guard replays (text "9999-12-31 23:59:59.999") (.integer 0)
#guard replays (.integer 0) (text "9999-12-31 23:59:59.999")
#guard replays (.integer 0) (.integer 0)

end Silmaril.Formats.Sqlite.DateTime.Pure
