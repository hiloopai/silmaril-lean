module

import Silmaril.Formats.Sqlite.DateTime.Thms
meta import Silmaril.Formats.Sqlite.DateTime.Defs

/-! Fixed-input regressions against SQLite 3.54.1. The C build and observation
profile are documented in `docs/projects/databases/sqlite-datetime-core.md`. -/

namespace Silmaril.Formats.Sqlite.DateTime

open Silmaril.SQLite.Relational (SqlValue)

private def text (s : String) : SqlValue := .text (.utf8 s)
private def eval (f : Function) (s : String) : EvalResult := evalFixed f [text s]
private def parsedIJD (s : String) : Option IJD :=
  (parseFixedText s).bind (·.computeJD.iJD)

-- Widths, date/time separators, defaults, and C-string termination.
#guard eval .datetime "00:01" = .value (text "2000-01-01 00:01:00")
#guard eval .datetime "2024-02-29T \tTT12:34:05z \r\n" = .value (text "2024-02-29 12:34:05")
#guard eval .datetime "2024-02-29T \rTT" = .value (text "2024-02-29 00:00:00")
#guard eval .datetime "2024-02-2912:34" = .value (text "2024-02-29 12:34:00")
#guard eval .date "2024-02-29\x00trailing" = .value (text "2024-02-29")
#guard eval .date "2024-2-29" = .value .null
#guard eval .date " 2024-02-29" = .value .null
#guard eval .date "2024-02-29t12:34" = .value .null
#guard eval .date "2024-02-29Z" = .value .null
#guard eval .date "2024-02-00" = .value .null
#guard eval .time "12:34:60" = .value .null
#guard eval .time "12:34:00." = .value .null
#guard eval .time "24:00:00.0001" = .value .null
#guard eval .datetime "-0001-12-31 24:00" = .value (text "-0002-01-01 00:00:00")
#guard eval .datetime "-0000-12-31 24:00" = .value (text "-0001-01-01 00:00:00")
#guard eval .datetime "2023-02-31 24:00:00.000" = .value (text "2023-03-04 00:00:00")

-- Explicit UTC, absent timezone, and pending versus consumed numeric offsets.
#guard (parseFixedText "12:00").any (fun s => !s.isUtc && s.tzMinutes == 0)
#guard (parseFixedText "12:00z").any (fun s => s.isUtc && s.tzMinutes == 0)
#guard (parseFixedText "12:00-00:00").any (fun s => s.isUtc && s.tzMinutes == 0)
#guard (parseFixedText "12:00+14:59").any (fun s =>
  !s.isUtc && s.tzMinutes == 899 && s.iJD.isNone && s.hms.isSome && s.ymd.isNone)
#guard eval .datetime "12:00+14:59" = .value (text "1999-12-31 21:01:00")
#guard eval .time "12:00+15:00" = .value .null
#guard (parseFixedText "2024-02-31 12:00+00:00").any (fun s =>
  s.isUtc && s.iJD.isNone && s.hms.isSome && s.ymd.isSome && s.nFloor == 2)
#guard (parseFixedText "2024-02-31 12:00+00:01").any (fun s =>
  s.isUtc && s.tzMinutes == 0 && s.iJD.isSome && s.hms.isNone && s.ymd.isNone && s.nFloor == 2)
#guard ((parseFixedText "2024-02-31").bind (fun s => (s.finish 1).toOption)).any (fun s =>
  s.iJD.isSome && s.ymd.isNone && s.nFloor == 2)
#guard ((parseFixedText "2024-02-31").bind (fun s => (s.finish 2).toOption)).any (fun s =>
  s.iJD.isSome && s.ymd.isSome && s.nFloor == 2)

-- iJD endpoints and binary64 steps around half a millisecond.
#guard parsedIJD "1970-01-01" = some unixEpoch
#guard parsedIJD "-4713-11-24 12:00" = some 0
#guard parsedIJD "-4713-11-24 11:59:59.9999" = some (-1)
#guard eval .datetime "-4713-11-24 12:00+00:01" = .value .null
#guard eval .datetime "-4713-11-24 11:59-00:01" = .value (text "-4713-11-24 12:00:00")
#guard parsedIJD "9999-12-31 23:59:59.9999" = some maxIJD
#guard eval .datetime "9999-12-31 23:59:59.9999" = .value (text "9999-12-31 23:59:59")
#guard eval .date "9999-12-31 24:00" = .value .null
#guard parsedIJD "1970-01-01 00:00:00.0004999999999999999" = some unixEpoch
#guard parsedIJD "1970-01-01 00:00:00.00049999999999999999" = some (unixEpoch + 1)
#guard parsedIJD "1970-01-01 00:00:00.0005" = some (unixEpoch + 1)
#guard parsedIJD "1970-01-01 00:00:00.9985" = some (unixEpoch + 999)
#guard parsedIJD "1970-01-01 00:00:59.999999+00:01" = some (unixEpoch - 1)
#guard eval .time "2024-01-01 00:00:59.99999" = .value (text "00:00:59")
#guard eval .time ("00:00:00." ++ String.ofList (List.replicate 310 '9')) =
  .unsupported .nonfiniteFraction
#guard eval .time ("24:00:00." ++ String.ofList (List.replicate 310 '0')) = .value (text "00:00:00")

-- SQL NULL, SQL arity error, and explicit scope limits.
#guard evalFixed .datetime [.null] = .value .null
#guard evalFixed .datetime [.blob "00:01".toUTF8] = .value (text "2000-01-01 00:01:00")
#guard evalFixed .timediff [.null] = .sqlError (.wrongArity .timediff 1)
#guard evalFixed .timediff [.null, .null] = .value .null
#guard evalFixed .strftime [] = .value .null
#guard evalFixed .datetime [] = .unsupported .currentTime
#guard eval .date "NoW" = .unsupported .currentTime
#guard eval .date "now " = .value .null
#guard eval .time "SUBSECOND" = .unsupported .currentTime
#guard eval .date " +.5e-2\t" = .unsupported .numericTimeValue
#guard eval .date " +.5e-\t" = .value .null
#guard evalFixed .date [.integer 7] = .unsupported .numericTimeValue
#guard evalFixed .datetime [text "2000-01-01", text "subsec"] = .unsupported .modifiers
#guard evalFixed .date [.text ⟨.utf16le, ByteArray.empty⟩] = .unsupported .inputEncoding
#guard eval .julianday "2000-01-01" = .unsupported (.function .julianday)

end Silmaril.Formats.Sqlite.DateTime
