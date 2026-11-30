module

import Silmaril.Numeric.SystemClock.Thms
meta import Silmaril.Numeric.SystemClock.Defs

open Silmaril.Numeric.SystemClock
open Silmaril.Numeric.Timestamp Silmaril.Numeric.UnixRepresentation

private def caller : Context := ⟨1, 2, 3, 4⟩

private def snapshot : Snapshot where
  read
    | .wall _ .precise => 1000000001
    | .wall _ .coarse => 999999999
    | .elapsed _ _ .monotonic => 1500001234
    | .elapsed _ _ .raw => 1700000000
    | .elapsed _ _ .coarse => 1500000000
    | .elapsed _ _ .boottime => 2500000000
    | .processCPU .. => 21
    | .threadCPU .. => 8
  resolution _ := ⟨1000, by decide⟩

private def highRes : Linux612.Configuration := ⟨⟨4000000, by decide⟩, true⟩

#guard (Linux612.clockGettime snapshot caller 0 .writable).output?.map
  (fun fields => (fields.secondsCount, fields.fraction.val)) = some (1, 1)
#guard (Linux612.clockGettime snapshot caller 5 .writable).output?.map
  (fun fields => (fields.secondsCount, fields.fraction.val)) = some (0, 999999999)
#guard (Linux612.clockGettime snapshot caller 2 .writable).output?.map
  TimespecFields.nanoseconds = some 21
#guard (Linux612.clockGettime snapshot caller 3 .writable).output?.map
  TimespecFields.nanoseconds = some 8
#guard (Linux612.clockGettime snapshot caller 4 .writable).output?.map
  TimespecFields.nanoseconds = some 1700000000
#guard (Linux612.clockGettime snapshot caller 7 .writable).output?.map
  TimespecFields.nanoseconds = some 2500000000
#guard (Linux612.clockGettime snapshot caller 0 .null).errno? = some .efault
#guard (Linux612.clockGettime snapshot caller 42 .fault).errno? = some .einval
#guard (Linux612.clockGettime snapshot caller (-3) .writable).status? = none
#guard (Linux612.clockGetres highRes caller 0 .null).status? = some 0
#guard (Linux612.clockGetres highRes caller 42 .null).errno? = some .einval
#guard (Linux612.clockGetres highRes caller 5 .fault).errno? = some .efault
#guard ((Linux612.clockGetres highRes caller 5 .writable).output?.join.map
  TimespecFields.nanoseconds) = some 4000000
#guard ((Linux612.clockGetres highRes caller 0 .writable).output?.join.map
  TimespecFields.nanoseconds) = some 1
#guard ((Linux612.clockGetres { highRes with highResolutionTimers := false } caller 3
  .writable).output?.join.map TimespecFields.nanoseconds) = some 1
#guard ((Linux612.gettimeofday snapshot caller.host .writable).output?.join.map
  TimevalFields.nanoseconds) = some 1000000000
#guard (Linux612.gettimeofday snapshot caller.host .null).status? = some 0
#guard (Linux612.gettimeofday snapshot caller.host .fault).errno? = some .efault
#guard timeReturn? (Linux612.time snapshot caller.host .writable) = some 0
#guard ((Linux612.time snapshot caller.host .writable).output?.bind TimeResult.stored).map
  Int64.toInt = some 0
#guard (Linux612.time snapshot caller.host .null).output?.bind TimeResult.stored = none
#guard (Linux612.time snapshot caller.host .fault).errno? = some .efault
#guard timeReturn? (Linux612.vdsoTime 0 false) = some 0
#guard timeReturn? (Linux612.vdsoTime (-1) false) = some (-1)

#guard (Posix2024.clockGettime snapshot caller ⟨true, true⟩ .monotonic).output?.map
  TimespecFields.nanoseconds = some 1500001000
#guard (Posix2024.clockGettime snapshot caller ⟨false, true⟩ .processCPU).errno? = some .einval
#guard (Posix2024.clockGetres snapshot caller ⟨true, true⟩ .unknown false).errno? = some .einval
#guard timeReturn? (Posix2024.time ⟨9223372036854775807⟩ false) = some 9223372036854775807
#guard (Posix2024.time ⟨9223372036854775808⟩ false).errno? = some .eoverflow
#guard (Posix2024.time ⟨-1⟩ false).errno? = none
#guard (Posix2018.gettimeofday .signed32 ⟨-1⟩).output?.map
  (fun fields => (fields.secondsCount, fields.fraction.val)) = some (-1, 999999)

#guard (FreeBSD142.clockGettime snapshot caller 9 .writable).output?.map
  TimespecFields.nanoseconds = some 1000000001
#guard (FreeBSD142.clockGettime snapshot caller 10 .writable).output?.map
  TimespecFields.nanoseconds = some 999999999
#guard (FreeBSD142.clockGetres caller ⟨10000000, by decide⟩ 42 .null).status? = some 0
#guard (FreeBSD142.clockGettime snapshot caller (-3) .writable).status? = none
#guard (FreeBSD142.clockGetres caller ⟨10000000, by decide⟩ 42 .writable).errno? = some .einval
#guard ((FreeBSD142.clockGetres caller ⟨10000000, by decide⟩ 10 .writable).output?.join.map
  TimespecFields.nanoseconds) = some 101

#guard (splitNanoseconds .signed32 2147483647999999999).toOption.map
  (fun fields => (fields.secondsCount, fields.fraction.val)) = some (2147483647, 999999999)
#guard (splitNanoseconds .signed32 2147483648000000000).toOption.isNone
#guard (splitNanoseconds .signed32 (-2147483648000000000)).toOption.map
  TimespecFields.nanoseconds = some (-2147483648000000000)
#guard (splitNanoseconds .signed32 (-2147483648000000001)).toOption.isNone
#guard (splitNanoseconds .signed64 9223372036854775807999999999).toOption.map
  (fun fields => (fields.secondsCount, fields.fraction.val)) = some (9223372036854775807, 999999999)
#guard (splitNanoseconds .signed64 9223372036854775808000000000).toOption.isNone
#guard (splitNanoseconds .signed64 (-9223372036854775808000000000)).toOption.map
  TimespecFields.nanoseconds = some (-9223372036854775808000000000)
#guard (splitNanoseconds .signed64 (-9223372036854775808000000001)).toOption.isNone
#guard (Logical96.ofWords? (-1) 999999999).map TimespecFields.nanoseconds = some (-1)
#guard (Logical96.ofWords? 0 1000000000).isNone

private def nextSeconds : Ticks .utcInstant .second := ⟨2147483648⟩

#guard WordFormat.int32.encode nextSeconds .second = .error .outOfRange
#guard WordFormat.int64.encode nextSeconds .second = .ok 2147483648
#guard WordFormat.int64.encode (⟨9223372036854775808⟩ : Ticks .utcInstant .nanosecond)
  .nanosecond = .error .outOfRange
#guard WordFormat.int64.encode (⟨-9223372036854775808⟩ : Ticks .utcInstant .nanosecond)
  .nanosecond = .ok Int64.minValue

#guard (Reading.delta? ⟨.elapsed 1 2 .monotonic, 0⟩ ⟨.elapsed 1 3 .monotonic, 1⟩).isNone
#guard (Reading.delta? ⟨.processCPU 1 2, 0⟩ ⟨.processCPU 1 3, 1⟩).isNone
#guard (Reading.delta? ⟨.processCPU 1 2, 0⟩ ⟨.threadCPU 1 2, 1⟩).isNone
#guard (Reading.unixTicks? ⟨.elapsed 1 2 .monotonic, 0⟩).isNone
