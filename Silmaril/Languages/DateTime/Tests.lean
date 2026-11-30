module

import Silmaril.Languages.DateTime.Thms
meta import Silmaril.Languages.DateTime.Interop.Defs

open Silmaril.Languages.DateTime
open Silmaril.Numeric.Timestamp Silmaril.Numeric.UnixRepresentation
open Silmaril.Numeric.Ieee754 (F64)

private def beforeEpoch : UnixNanos := ⟨-1⟩
private def epochFields : CivilTime := ⟨⟨1970, 1, 1⟩, 0, 0, 0, 0⟩

-- Rust's unsigned duration carries independently of the signed wall coordinate.
#guard (Rust.Duration.new? 1 2000000001).map Rust.Duration.asNanos = some 3000000001
#guard (Rust.Duration.new? 18446744073709551615 1000000000).isNone
#guard Rust.Duration.debugUnit ⟨0, 1001⟩ = .microsecond
#guard (Rust.SystemTime.ofTicks? beforeEpoch).map Rust.SystemTime.debugFields =
  some (-1, 999999999)
#guard Rust.SystemTime.unixEpoch.durationSince ⟨-1, 999999999⟩ = .ok 1
#guard (⟨-1, 999999999⟩ : Rust.SystemTime).durationSince Rust.SystemTime.unixEpoch = .error 1
#guard (Rust.SystemTime.checkedSub Rust.SystemTime.unixEpoch ⟨0, 1⟩).map
  Rust.SystemTime.toTicks = some beforeEpoch
#guard (Rust.SystemTime.checkedAdd ⟨Int64.maxValue, 999999999⟩ ⟨0, 1⟩).isNone

-- Same instant, yet different whole-second observations.
#guard (Chrono.UtcDateTime.ofTicks? beforeEpoch).map Chrono.UtcDateTime.timestamp = some (-1)
#guard (Go.Time.unix 0 (-1)).bind (·.unixCount? .second) = some (-1)
#guard (Jiff.Timestamp.fromNanosecond (-1)).toOption.map Jiff.Timestamp.asSecond = some 0
#guard Cpp.SystemTime.toTimeT ⟨-1⟩ = 0
#guard (Jiff.Timestamp.new (-2) 999999999).toOption.map Jiff.Timestamp.subsecNanosecond = some (-1)
#guard (Chrono.UtcDateTime.ofTicks? ⟨9223372036854775808⟩).isSome
#guard (Chrono.UtcDateTime.ofTicks? ⟨9223372036854775808⟩).bind (·.timestampNanosOpt) = none
#guard ((Chrono.UtcDateTime.fromTimestamp 0 0).bind (·.checkedAddSigned ⟨-1, by decide⟩)).map
  Chrono.UtcDateTime.toTicks = some beforeEpoch
#guard (Jiff.Timestamp.fromNanosecond (Jiff.minSecond * 1000000000 - 1)).toOption.isNone
#guard (Jiff.Timestamp.fromNanosecond ((Jiff.maxSecond + 1) * 1000000000 - 1)).toOption
  |>.any (fun t => (t.checkedAdd ⟨1, by decide⟩).toOption.isNone)

-- C/POSIX normalization and successful time_t(-1). Large values can overflow tm_year.
#guard (CPosix.gmtimeR 0).toOption.map (fun fields =>
  (fields.civil, fields.tmWday, fields.tmYday)) = some (epochFields, 4, 0)
#guard (CPosix.mktimeUtc ⟨70, 0, 1, 0, 0, -1⟩).toOption.map Prod.fst = some (-1)
#guard (CPosix.mktimeUtc ⟨69, 12, 1, 0, 0, 0⟩).toOption.map Prod.fst = some 0
#guard CPosix.gmtimeR Int64.maxValue = .error .eoverflow
#guard (CPosix.difftime 9007199254740993 0).bits = 0x4340000000000000
#guard (CPosix.gmtimeR 0).toOption.map (fun tm => CPosix.strftime tm .dateAndTime 20)
  = some (.written 19)
#guard (CPosix.gmtimeR 0).toOption.map (fun tm => CPosix.strftime tm .dateAndTime 19)
  = some .zero
#guard (CPosix.gmtimeR 0).toOption.map (fun tm => CPosix.strftime tm .empty 20)
  = some .zero

-- C++ truncation, native duration bounds, locale facet and format errors.
#guard ((⟨-1500⟩ : Cpp.Duration .millisecond).cast? .second).map Cpp.Duration.count = some (-1)
#guard (Cpp.SystemTime.fromTimeT? 9223372037).isNone
#guard (Cpp.SystemTime.fromTimeT? 9223372036).isSome
#guard Cpp.SystemTime.formatSeconds ⟨-1⟩ .seconds (.localized ',') =
  .ok (59, ',', 999999999)
#guard Cpp.SystemTime.formatSeconds ⟨0⟩ .invalid .classic = .error .formatError

-- CPython binary64 multiply and ties-to-even at the microsecond boundary, and error classes.
#guard (Python.UtcDateTime.fromTimestampFloat (F64.ofBits 0xbea0c6f7a0b5ed8d)).toOption.map
  Python.UtcDateTime.toMicros = some ⟨0⟩
#guard (Python.UtcDateTime.fromTimestampFloat (F64.ofBits 0x3eb92a737110e454)).toOption.map
  Python.UtcDateTime.toMicros = some ⟨2⟩
#guard (Python.UtcDateTime.fromTimestampFloat (F64.ofBits 0x7ff8000000000000)).map
  Python.UtcDateTime.toMicros = .error .valueError
#guard (Python.UtcDateTime.fromTimestampFloat (F64.ofBits 0x7ff0000000000000)).map
  Python.UtcDateTime.toMicros = .error .overflowError
#guard (Python.UtcDateTime.fromTimestampInt Int64.maxValue.toInt).map
  Python.UtcDateTime.toMicros = .error .osErrorOverflow
#guard (Python.UtcDateTime.fromTimestampInt 253402300800).map
  Python.UtcDateTime.toMicros = .error .valueError
#guard (Python.UtcDateTime.fromTimestampInt 0).toOption.map (·.timestamp.bits) = some 0
#guard (Python.UtcDateTime.ofMicros ⟨253402300799000001⟩).toOption.map (·.timestamp.bits) =
  (Python.UtcDateTime.fromTimestampInt 253402300799).toOption.map (·.timestamp.bits)
#guard ((Python.UtcDateTime.fromTimestampInt 253402300799).toOption.bind (fun d =>
    (Python.Timedelta.fromParts 0 1 0).toOption.bind (fun dt => (d.add dt).toOption))).isNone

-- Format dialects differ on identical fractions. Python's datetime intercepts %f.
#guard (Chrono.UtcDateTime.ofTicks? ⟨120000000⟩).map (·.formatFraction .dotF)
  = some (.ok (some (true, 3, 120)))
#guard (Chrono.UtcDateTime.ofTicks? ⟨120000000⟩).map (·.formatFraction .invalid)
  = some (.error .fmtError)
#guard (Jiff.Timestamp.fromNanosecond 120000000).toOption.map (·.formatFraction .dotF)
  = some (.ok (some (true, 2, 12)))
#guard (Jiff.Timestamp.fromNanosecond 0).toOption.map (·.formatFraction .percentF)
  = some (.ok (some (false, 1, 0)))
#guard (Python.UtcDateTime.ofMicros ⟨123456⟩).toOption.map (·.strftime .percentF)
  = some (.sixDigits 123456)
#guard (Python.UtcDateTime.ofMicros ⟨123456⟩).toOption.map (·.isoformatFraction .milliseconds)
  = some (.ok (some (3, 123)))
#guard (CPosix.gmtimeR 0).toOption.map (fun tm => CPosix.strftime tm .percentF 3)
  = some (.written 2)
#guard (Go.Time.unix 0 120000000).map (·.format .rfc3339Nano)
  = some (.utcSuffix (some (2, 12)))
#guard (Go.Time.unix 0 120000000).map (·.format .fixedMillis)
  = some (.utcSuffix (some (3, 120)))
#guard (Go.Time.unix 0 0).map (·.format .percentDate) = some (.literal "%Y-%m-%d")

-- Go Date carries overflowing fields. UnixNano and Time.Sub have distinct range behavior.
#guard (Go.Time.dateUTC 1969 13 1 0 0 0 0).map Go.Time.toTicks = some ⟨0⟩
#guard (Go.Time.unix Int64.maxValue 0).isNone
#guard (Go.Time.dateUTC 1 1 1 0 0 0 0).bind (·.unixCount? .nanosecond) = none
#guard ((Go.Time.unix 10000000000 0).bind (fun later =>
  (Go.Time.unix 0 0).map (later.sub ·))) = some Int64.maxValue

example (origin : ClockOrigin) :
    Python.elapsedNs (Sample.record .pythonMonotonic origin 32)
      (Sample.record .pythonMonotonic origin 2) = 30 := by
  rw [Python.elapsedNs, Sample.difference_record]
  decide

example (origin : ClockOrigin) :
    let earlier := Sample.record .rustInstant origin 10
    let later := Sample.record .rustInstant origin 30
    (Rust.Instant.durationSince later earlier).asNanos = 20 ∧
      (Rust.Instant.durationSince earlier later).asNanos = 0 := by
  simp only [Rust.Instant.durationSince, Rust.Instant.checkedDurationSince, Sample.difference_record]
  decide

example (origin : ClockOrigin) (wall : Go.Time) :
    let a : Go.Observation origin := ⟨wall, some (Sample.record .goMonotonic origin 30)⟩
    let b : Go.Observation origin := ⟨wall, some (Sample.record .goMonotonic origin 10)⟩
    a.sub b = 20 ∧ a.stripMonotonic.sub b = 0 := by
  dsimp [Go.Observation.sub, Go.Observation.stripMonotonic]
  rw [Sample.difference_record]
  simp [Go.Time.sub]
  decide

-- Parquet flooring goes to the preceding microsecond, while exact rejects the fraction.
#guard toParquet beforeEpoch .micros .exact = .error .precisionLoss
#guard toParquet beforeEpoch .micros .floor = .ok (-1)
#guard toParquet beforeEpoch .nanos .exact = .ok (-1)
#guard toParquet (⟨9223372036854775808⟩ : UnixNanos) .nanos .floor = .error .outOfRange
#guard (Python.UtcDateTime.fromTimestampInt (-1)).toOption.bind (·.toParquetDate?) = some (-1)
