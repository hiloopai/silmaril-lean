# Unix, system, and Web clock observations

The Lean APIs take clock readings and report each call's logical outcome. The
environment supplies the timekeeper values, task identities and call snapshots.
A successful C call carries its exact return value and output fields. A
modeled failure carries its errno. A fault describes the return and errno
only. A partial memory write can occur on the syscall path.

## Pinned sources and coverage

| Profile | Entry points and modeled contract | Pinned source |
| --- | --- | --- |
| POSIX.1-2024, Issue 8 | `clock_gettime` and `clock_getres` for realtime, monotonic and the two optional calling-task CPU clocks. A signed 64-bit `time_t` profile. An unknown clock produces `EINVAL`, even with a null `res`. `clock_gettime` reports `EOVERFLOW` for seconds outside the selected width. `time` has a scalar seconds return and optional store. The modeled `time` implementation reports the allowed `EOVERFLOW` on overflow. | [Clock calls](https://pubs.opengroup.org/onlinepubs/9799919799/functions/clock_getres.html), [time](https://pubs.opengroup.org/onlinepubs/9799919799/functions/time.html), [types](https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/sys_types.h.html), [epoch §4.19](https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap04.html#tag_04_19) |
| POSIX.1-2017, Issue 7, 2018 edition | Legacy XSI `gettimeofday` with a writable `tp`, null `tzp`, and a supplied epoch reading in microseconds whose seconds fit the selected signed width. Success is zero and a normalized seconds/microseconds pair. The Issue 7 contract defines no errors. | [gettimeofday](https://pubs.opengroup.org/onlinepubs/9699919799/functions/gettimeofday.html), [sys/time.h](https://pubs.opengroup.org/onlinepubs/9699919799/basedefs/sys_time.h.html) |
| Linux v6.12, x86-64 LP64, POSIX timers enabled | Syscall paths for `clock_gettime`, `clock_getres`, `gettimeofday` with null `tz`, and `time`. Selectors 0–7 cover precise realtime, monotonic, calling-process CPU, calling-thread CPU, raw monotonic, coarse realtime, coarse monotonic and boottime. Covered unknown static IDs give `EINVAL`. Required output faults give `EFAULT`. A null `res`, `tv`, or `tloc` suppresses that store. Alarm, TAI and dynamic selectors are outside this profile. | Commit [adc218676eef](https://github.com/torvalds/linux/tree/adc218676eef25575469234709c2d87185ca223a), [IDs](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/include/uapi/linux/time.h#L47-L66), [clock reads and resolution](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/kernel/time/posix-timers.c#L1147-L1285), [CPU clock resolution](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/kernel/time/posix-cpu-timers.c#L159-L177), [calling-task CPU selectors](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/kernel/time/posix-cpu-timers.c#L1592-L1623), [time and gettimeofday](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/kernel/time/time.c#L62-L155) |
| glibc 2.40, x86-64 Linux LP64 on the preceding kernel | The ABI has signed 64-bit seconds and signed 64-bit C fractional fields. The Lean records refine the fractional values to the normalized success domain. The logical results with valid destinations cover libc's syscall and vDSO paths for the selected clocks. Syscall and vDSO `time` both read a cached realtime base, which can lag the fresh realtime read across a seconds boundary. The vDSO projection has a separate input for its published base. Fault cases describe syscall paths. | Commit [3d1aed874918](https://github.com/bminor/glibc/tree/3d1aed874918c466a4477af1da35983ab036690e), [x86 types](https://github.com/bminor/glibc/blob/3d1aed874918c466a4477af1da35983ab036690e/sysdeps/unix/sysv/linux/x86/bits/typesizes.h), [timespec](https://github.com/bminor/glibc/blob/3d1aed874918c466a4477af1da35983ab036690e/time/bits/types/struct_timespec.h), [timeval](https://github.com/bminor/glibc/blob/3d1aed874918c466a4477af1da35983ab036690e/time/bits/types/struct_timeval.h), [gettime](https://github.com/bminor/glibc/blob/3d1aed874918c466a4477af1da35983ab036690e/sysdeps/unix/sysv/linux/clock_gettime.c), [getres](https://github.com/bminor/glibc/blob/3d1aed874918c466a4477af1da35983ab036690e/sysdeps/unix/sysv/linux/clock_getres.c), [time dispatch](https://github.com/bminor/glibc/blob/3d1aed874918c466a4477af1da35983ab036690e/sysdeps/unix/sysv/linux/time.c), [gettimeofday dispatch](https://github.com/bminor/glibc/blob/3d1aed874918c466a4477af1da35983ab036690e/sysdeps/unix/sysv/linux/gettimeofday.c), [Linux cached seconds](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/kernel/time/timekeeping.c#L1012-L1039), [Linux vDSO reads](https://github.com/torvalds/linux/blob/adc218676eef25575469234709c2d87185ca223a/lib/vdso/gettimeofday.c#L316-L429) |
| FreeBSD 14.2, amd64 kernel logical calls | `clock_gettime` and `clock_getres` cover realtime, monotonic and uptime, including their `_PRECISE` and `_FAST` choices. Default realtime and monotonic select the corresponding precise readings. The covered clocks report the same timecounter-derived resolution, including fast clocks. A null `res` succeeds before selector validation. Dynamic CPU selectors are outside the profile. | Commit [c8918d6c7412](https://github.com/freebsd/freebsd-src/tree/c8918d6c7412fce87922e9bd7e4f5c7d7ca96eb7), [IDs and aliases](https://github.com/freebsd/freebsd-src/blob/c8918d6c7412fce87922e9bd7e4f5c7d7ca96eb7/sys/sys/_clock_id.h#L47-L83), [clock reads and resolution](https://github.com/freebsd/freebsd-src/blob/c8918d6c7412fce87922e9bd7e4f5c7d7ca96eb7/sys/kern/kern_time.c#L232-L477) |
| ECMA-262, 16th edition, 2025 | Finite `Date.now()` values are integral wall-clock epoch milliseconds in the closed ±8,640,000,000,000,000 ms interval. The input is an ECMAScript wall observation, so the profile assumes no particular earlier clock quantizer or `TimeClip` call. Every in-range integer converts exactly to binary64. | [§21.4.1.1](https://262.ecma-international.org/16.0/#sec-time-values-and-time-range), [§21.4.3.1](https://262.ecma-international.org/16.0/#sec-date.now) |
| W3C High Resolution Time Level 3, Working Draft 6 November 2026 | `performance.now()` subtracts the global's time origin from the coarsened monotonic reading. `performance.timeOrigin` subtracts the group's estimated monotonic Unix epoch from that origin. The coarsening resolution is 100 μs or coarser by default, and 5 μs or coarser with cross-origin isolated capability. The Lean profile implements deterministic fixed buckets on a nanosecond grid, with monotone bucket outputs and a floor instance. Durations are converted to finite nearest-even binary64 milliseconds. | [Clocks](https://www.w3.org/TR/2026/WD-hr-time-3-20261106/#sec-clocks), [time origin and coarsening](https://www.w3.org/TR/2026/WD-hr-time-3-20261106/#sec-time-origin), [DOMHighResTimeStamp](https://www.w3.org/TR/2026/WD-hr-time-3-20261106/#sec-domhighrestimestamp), [Performance](https://www.w3.org/TR/2026/WD-hr-time-3-20261106/#sec-performance) |
| Parquet Format 2.14.0 and parquet-java 1.16.0 | Modern `TIMESTAMP` uses an INT64 plus its unit and `isAdjustedToUTC`. The wall adapter selects the UTC policy and checks exact scaling and range. The legacy reader profile uses a signed Julian day and subday nanoseconds. The adapter selects the existing proleptic UTC interpretation. | [LogicalTypes.md](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md), [Encodings.md](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Encodings.md#L53-L66), [NanoTime layout](https://github.com/apache/parquet-java/blob/402c3810c372d29603e181771acebfecc71bef61/parquet-column/src/main/java/org/apache/parquet/example/data/simple/NanoTime.java#L27-L65) |

## Interpretation and laws

A `Source` includes a host and, where relevant, a boot/time-namespace or
process/thread lifetime key. A count from a different source cannot be
subtracted through `Reading.delta?`, even for identical clock classes and
counts. Realtime projects to nominal Unix ticks. The exact grid adapter takes
a supported [physical clock convention](unix-clock.md) through
[UnixInterop](unix-interop.md), with the [UnixProfiles](unix-profiles.md) Linux
step convention available explicitly. Source tagging and representable time
coordinates leave synchronization, drift and physical clock accuracy to the
environment.

POSIX readings in the nonnegative grid interval are floored to the reported
resolution. The profile keeps a supplied negative reading unchanged. Linux
precise and coarse inputs come from different sampling paths. The
configuration determines reported resolution. The built-in CPU selectors
report 1 ns, coarse selectors report the configured kernel tick, and the
other covered selectors report the high-resolution timer setting, either
1 ns or the tick interval. The FreeBSD fast and precise clocks can return
different values even when their reported resolution agrees. The Lean
accuracy counterexample constructs two readings with the same reported
resolution and arbitrarily different agreement with a reference.

The C record projection uses Euclidean seconds and fractions. At −1 ns
the pair is (−1 s, 999,999,999 ns). Its microsecond projection is
(−1 s, 999,999 μs), exactly 999 ns below the input. Across the full range,
that projection discards between 0 and 999 ns. The projection theorems for
Linux `gettimeofday` and `time` assume the same logical snapshot. Separate
real calls can sample at different times. A successful seconds value can
equal the bit pattern of the `time` error sentinel. The call model preserves
the outcome and optional store in addition to the scalar return.

`Date.now()` can step backwards. An HR-Time comparison requires the same
origin or the same group's estimated epoch, including its reference point.
`rebase_now` proves that adding the exact `timeOrigin` and `now` durations
cancels the global's time origin before rounding. Separate binary64
conversions can lose this algebraic equality. The model proves that
chronologically ordered coarsened reads remain ordered through finite
binary64 encoding. The estimated epoch is monotonic-clock calibration and
may differ from a wall-clock `Date.now()` value even at the global origin.

| Representation | Count and overflow |
| --- | --- |
| Signed 32-bit Unix word | `WordFormat.int32` with an explicit tick unit. In seconds, the last positive value is 2,147,483,647 (2038-01-19 03:14:07 UTC) and the next second overflows. |
| Signed 64-bit Unix word | `WordFormat.int64` with an explicit tick unit. The bounds are −2⁶³ through 2⁶³−1 in that unit. A signed nanoseconds word reaches its upper bound much sooner than a signed seconds word. Exact conversion rejects an off-grid value before checking width. |
| Logical seconds + fraction (96 bits) | A signed 64-bit seconds value and a nanosecond fraction in [0, 10⁹) that round-trips through UInt32. The second field range determines overflow. The record specifies logical fields only. |
| Parquet INT96 | Twelve bytes with little-endian nanoseconds since midnight in the first eight and a signed Julian day in the last four. Epoch zero has day 2,440,588. The maximum logical 64-bit seconds word cannot be expressed in the signed Julian-day field. |

The checked signed widths include both boundaries. Encoding a normalized
pair succeeds exactly when its denotation matches the input. Encoding a
Parquet timestamp preserves the reading's exact epoch ticks on success,
and rejects opaque clock sources. [Shared Unix representations](unix-representation.md) ·
[Parquet INT96](../databases/parquet-int96.md) · [Parquet TIMESTAMP](../databases/parquet-timestamp-annotation.md)

## Regression coverage

The three Lean suites check signed boundaries and first overflows,
pre-epoch fractions, Linux and FreeBSD clock selectors, return/errno/null
behavior, the fresh/cached seconds boundary, CPU resolution, the Web
coarsening thresholds and cross-context comparisons, and both Parquet
representations. They check deterministic observations against the pinned
contracts in the source matrix. System integration concerns outside the
model include pointer dereferences, vDSO availability and signals, C
padding and byte layout, actual kernel clock traces, and browser-specific
jitter policies.

```sh
lake build --wfail \
  +Silmaril.Numeric.SystemClock.Tests \
  +Silmaril.Numeric.WebClock.Tests \
  +Silmaril.Formats.Parquet.ClockTimestamp.Tests
```
