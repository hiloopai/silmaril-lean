module

import Silmaril.Formats.Parquet.ClockTimestamp.Thms
meta import Silmaril.Formats.Parquet.ClockTimestamp.Defs

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.ClockTimestamp
open Silmaril.Numeric.SystemClock

private def wall (nanos : Int) : Reading := ⟨.wall 0 .precise, nanos⟩

#guard toTimestamp (wall 1000) .micros = some (.ok 1)
#guard toTimestamp (wall 1000) .millis = some (.error .precisionLoss)
#guard toTimestamp (wall 9223372036854775808) .nanos = some (.error .outOfRange)
#guard (toTimestamp ⟨.threadCPU 0 0, 1000⟩ .micros).isNone
#guard (toInt96? ⟨.elapsed 0 0 .monotonic, 0⟩).isNone
#guard (toInt96? (wall (-1))).map (fun word =>
  (word.julianDay.toInt, word.nanosecondOfDay.val)) = some (2440587, 86399999999999)
#guard (toInt96? (wall 0)).map Int96.Payload.encode =
  some [0, 0, 0, 0, 0, 0, 0, 0, 140, 61, 37, 0]
#guard (ofUnixLogical96? ⟨(-1 : Int64), 999999999⟩).map (fun word =>
  (word.toTicks .prolepticUtc).ticks) = some (-1)
