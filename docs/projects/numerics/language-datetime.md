# Pinned datetime APIs

Each row below has its own definitions and observable results. Unix wall
values use the epoch of 1970-01-01 00:00:00 UTC and the existing
`Timestamp.Ticks` scale.
UTC field conversions use the proleptic Gregorian calendar on uniform
86,400-second days. Elapsed clocks take a caller-supplied clock instance
and origin. Their samples support same-origin differences.
[Lean entry point](../../../Silmaril/Languages/DateTime/Thms.lean) ·
[Timestamp ticks](../../../Silmaril/Numeric/Timestamp/Defs.lean)

| API and pinned platform | Construction and conversion | Arithmetic and range | Selected formatting observations |
| --- | --- | --- | --- |
| [Rust std 1.85.0](../../../Silmaril/Languages/DateTime/Rust/Defs.lean), `x86_64-unknown-linux-gnu` | `UNIX_EPOCH`, Unix `SystemTime` field adapter, `Duration::new` carry and `as_nanos` | Signed i64 floor seconds with normalized nanoseconds for wall values. u64 seconds for durations. Checked wall add and subtract, signed outcome of wall `duration_since`, checked and saturating `Instant::duration_since` | Unix `SystemTime` Debug fields and plain `Duration` Debug suffix selection |
| [Chrono 0.4.40](../../../Silmaril/Languages/DateTime/Chrono/Defs.lean), Rust std profile above, ordinary UTC seconds | `DateTime<Utc>::from_timestamp`, floor `timestamp` plus nonnegative subsecond nanos, `timestamp_nanos_opt` | Years −262143 through 262142. Nanosecond getter has the narrower i64 range. Checked addition of `TimeDelta` in ±i64::MAX milliseconds | `%f` prints nine digits with no dot. `%.f` emits zero, three, six or nine digits, with a dot when present. `%.3f` truncates. Invalid items fail during Display |
| [Jiff 0.2.1](../../../Silmaril/Languages/DateTime/Jiff/Defs.lean), Rust std profile above, UTC display | `Timestamp::new` checks the input pair and aligns its signs. `from_nanosecond` checks the narrower timestamp interval. Seconds and milliseconds truncate toward zero | Timestamp bounds reserve 25h59m59s at either end of the civil range. Checked addition covers fixed `SignedDuration` | Fallible `fmt::strtime::format`. `%f` trims zeroes with at least one digit. `%.f` includes a dot for nonzero fractions and is empty at zero. `%.3f` truncates to three digits |
| [C17 and POSIX.1-2024](../../../Silmaril/Languages/DateTime/CPosix/Defs.lean), glibc 2.39 Linux x86-64 LP64, `TZ=UTC0` and `LC_TIME=C` | `gmtime_r`, UTC `localtime_r`, UTC `mktime` and GNU `timegm`. Normalization carries out-of-range input fields and returns weekday and day of year | Signed i64 `time_t`, signed i32 `tm_year` checked separately. `mktime` can succeed with −1. `difftime` rounds an exact seconds difference to binary64 under nearest-even | `strftime` byte counts for `%F %T` on four-digit years 1000–9999, an empty format, and glibc's literal `%f`. Capacity includes the NUL. Empty output and insufficient capacity both return zero |
| [C++20 chrono](../../../Silmaril/Languages/DateTime/Cpp/Defs.lean), GCC/libstdc++ 14.2.0 on the same LP64 profile | `system_clock` Unix epoch, `to_time_t` truncation to seconds, `from_time_t` for representable nanoseconds | Signed 64-bit `system_clock` and `steady_clock` nanosecond reps. Specified domain of signed time-point addition and steady difference. Integral decimal duration conversions truncate on division | Nanosecond `sys_time` with `%S` and nine fractional digits. Classic decimal point or the selected `L` locale's facet. Malformed runtime specs report `format_error` |
| [CPython 3.13.0](../../../Silmaril/Languages/DateTime/Python/Defs.lean), Linux x86-64 with glibc 2.39, aware built-in UTC `datetime` | Civil constructor with microsecond fields, integer and binary64 `fromtimestamp(..., UTC)`, binary64 `timestamp()` | Years 1–9999. Integer `timedelta` normalization and checked datetime addition. Float input multiplies the signed fraction in binary64 before rounding ties to even microseconds. `monotonic_ns` and `perf_counter_ns` use the same pinned clock profile | `datetime.strftime('%f')` emits six digits. Other directives delegate to platform and locale behavior. `isoformat` fraction contracts cover automatic, seconds, milliseconds, microseconds and invalid options |
| [Go 1.24.0](../../../Silmaril/Languages/DateTime/Go/Defs.lean), standard `linux/amd64` toolchain, UTC views | `time.Unix(sec,nsec).UTC()` normalizes signed nanos. `time.Date(..., time.UTC)` carries overflowing fields. Unix seconds, milliseconds, microseconds and nanos expose floor counts | Signed int64 Unix and internal seconds both fit. Narrow getters are modeled only when representable. Wall `Add` is scoped to exact internal arithmetic and `Sub` saturates. Monotonic data takes precedence in `Sub` when present on both observations | UTC suffix observations for `time.RFC3339`, `time.RFC3339Nano` and `2006-01-02T15:04:05.000Z07:00`. `%Y-%m-%d` is literal text under Go's reference-time layout rules |

The formatting outputs record observable fields, precision, suffixes, byte
counts, and failure classes for the listed patterns. Full calendar text,
general parsing, locale databases, and time zone and daylight-saving
resolution are outside the modeled domain. For C, the `tm_mday` input is
one-based, `tm_mon` is zero-based, and `tm_year` is relative to 1900.
The UTC wrapper assumes nonpositive `tm_isdst` on `mktime` input.
The `strftime` buffer must be valid for its supplied size. Seeing
`time_t(-1)` alone is insufficient to diagnose overflow.

Rust std's Debug contract concerns the pinned implementation. Chrono
uses ordinary `format` with its default decimal-point behavior. Chrono's
leap-label extension is outside the constructor's input type in this
profile. Jiff's Display wrapper can panic on a formatting failure. C++
rep periods are seconds, milliseconds, microseconds and nanoseconds.
The signed arithmetic guards mark where a result has defined
implementation arithmetic, including the floored-day conversion in
`%S`. Compile-time checked malformed C++ format literals yield a
diagnostic. The C++ clock profile assumes the Linux clock-gettime build
paths for realtime and steady time.

CPython distinguishes NaN and invalid calendar fields (`ValueError`),
nonrepresentable `time_t` (`OverflowError`), and libc UTC breakdown
overflow (`OSError` with `EOVERFLOW`). Inputs whose `tm_year` can be
returned by libc but whose subsequent year-plus-1900 overflows a C int
are outside the profile. Go's `Date` row admits signed 32-bit fields on
the 64-bit implementation. Go `Time`'s zero value is year 1, and its
`UnixNano` falls outside the documented range. Go's `UTC` result and
serialized wall values are represented without a monotonic sample.

## Interoperability and checks

- On one shared nominal instant, Chrono's seconds agree with Go's.
  At −1 ns both report −1, while Jiff's `as_second` and libstdc++'s
  `to_time_t` report 0. At 120 ms Chrono's `%.f` observes three digits,
  while Jiff's `%.f` and Go's RFC3339Nano observe two.
  [Laws](../../../Silmaril/Languages/DateTime/Thms.lean) ·
  [Regressions](../../../Silmaril/Languages/DateTime/Tests.lean)
- The UTC Parquet INT64 `TIMESTAMP` projection accepts exact encodings
  precisely at equal denotation. Under the explicit floor policy,
  successful encodings lose a nonnegative amount strictly below one
  destination tick. The count must still fit the signed payload. The
  separate Parquet DATE bridge recovers Python's extracted Gregorian
  UTC date on successful conversion.
  [Parquet format 2.10.0, logical types](https://github.com/apache/parquet-format/blob/b9c4fa81c3be13dc98760c92b037fa4dd465cef8/LogicalTypes.md#timestamp)
- Python UTC `timestamp()` fits the shared binary64 encoder and inherits
  its half-ULP error bound in seconds. The wall representation round trip
  for Rust preserves the signed seconds and nanosecond fields.
  [Unix representation](unix-representation.md)
- An application can supply an exact sample of the existing Linux realtime
  profile. On a modeled positive leap insertion, the returned Unix reading
  is one nominal second below the sharp convention. The theorem assumes
  the supplied sample obeys the selected clock map. Wall-clock precision,
  clock adjustments, configuration and sampling are external.
  [Unix profiles and deployment assumptions](unix-profiles.md)

```sh
lake build --wfail +Silmaril.Languages.DateTime.Tests
make check CHECK_TARGETS=+Silmaril.Languages.DateTime.Tests
```

## Pinned sources

The rows use release source at the commits linked below. The POSIX edition
and platform assumptions delimit the C and system-clock claims.

- Rust std and core 1.85.0, Linux wall and `Instant` PAL, and the core
  `Duration` representation, carry, and Debug code.
  [std time](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/library/std/src/time.rs) ·
  [Unix PAL](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/library/std/src/sys/pal/unix/time.rs) ·
  [core time](https://github.com/rust-lang/rust/blob/4d91de4e48198da2e33413efdcd9cd2cc0c46688/library/core/src/time.rs)
- Chrono 0.4.40 timestamp, packed date limits, duration bounds,
  and fractional format items.
  [DateTime](https://github.com/chronotope/chrono/blob/2b7a28ebe9c6be2d81579732f40ce14c8f5e104c/src/datetime/mod.rs) ·
  [NaiveDate](https://github.com/chronotope/chrono/blob/2b7a28ebe9c6be2d81579732f40ce14c8f5e104c/src/naive/date/mod.rs) ·
  [TimeDelta](https://github.com/chronotope/chrono/blob/2b7a28ebe9c6be2d81579732f40ce14c8f5e104c/src/time_delta.rs) ·
  [strptime/strftime directives](https://github.com/chronotope/chrono/blob/2b7a28ebe9c6be2d81579732f40ce14c8f5e104c/src/format/strftime.rs)
- Jiff 0.2.1 timestamp, narrowed epoch range, fixed duration and
  strtime formatting.
  [Timestamp](https://github.com/BurntSushi/jiff/blob/921f2cc74b0be71ec7cd806ddd4bd5a5b375bea2/src/timestamp.rs) ·
  [Bounds](https://github.com/BurntSushi/jiff/blob/921f2cc74b0be71ec7cd806ddd4bd5a5b375bea2/src/util/t.rs) ·
  [SignedDuration](https://github.com/BurntSushi/jiff/blob/921f2cc74b0be71ec7cd806ddd4bd5a5b375bea2/src/signed_duration.rs) ·
  [strtime](https://github.com/BurntSushi/jiff/blob/921f2cc74b0be71ec7cd806ddd4bd5a5b375bea2/src/fmt/strtime/mod.rs)
- ISO/IEC 9899:2018 §7.27 and POSIX.1-2024 (Issue 8), Base Definitions
  §4.19 and time interfaces.
  [C17](https://www.iso.org/standard/74528.html) ·
  [Epoch](https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap04.html#tag_04_19) ·
  [time.h](https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/time.h.html) ·
  [gmtime](https://pubs.opengroup.org/onlinepubs/9799919799/functions/gmtime.html) ·
  [mktime](https://pubs.opengroup.org/onlinepubs/9799919799/functions/mktime.html) ·
  [strftime](https://pubs.opengroup.org/onlinepubs/9799919799/functions/strftime.html)
- glibc 2.39 time conversion, formatting fallback and difference arithmetic.
  The x86-64 build uses 64-bit `time_t` and a 64-bit significand in
  `long double`, with the default binary64 rounding environment.
  [glibc time directory](https://github.com/bminor/glibc/tree/ef321e23c20eebc6d6fb4044425c00e6df27b05f/time) ·
  [difftime implementation](https://github.com/bminor/glibc/blob/ef321e23c20eebc6d6fb4044425c00e6df27b05f/time/difftime.c)
- C++20 public final working draft N4861, and the GCC 14.2.0
  implementation definitions and formatter.
  [N4861](https://www.open-std.org/jtc1/sc22/wg21/docs/papers/2020/n4861.pdf) ·
  [chrono header](https://github.com/gcc-mirror/gcc/blob/04696df09633baf97cdbbdd6e9929b9d472161d3/libstdc%2B%2B-v3/include/bits/chrono.h) ·
  [chrono formatter](https://github.com/gcc-mirror/gcc/blob/04696df09633baf97cdbbdd6e9929b9d472161d3/libstdc%2B%2B-v3/include/bits/chrono_io.h) ·
  [clock implementation](https://github.com/gcc-mirror/gcc/blob/04696df09633baf97cdbbdd6e9929b9d472161d3/libstdc%2B%2B-v3/src/c%2B%2B11/chrono.cc)
- CPython 3.13.0 UTC conversion, rounding and formatting.
  [datetime documentation](https://docs.python.org/release/3.13.0/library/datetime.html) ·
  [time documentation](https://docs.python.org/release/3.13.0/library/time.html) ·
  [datetime implementation](https://github.com/python/cpython/blob/60403a5409ff2c3f3b07dd2ca91a7a3e096839c7/Modules/_datetimemodule.c) ·
  [time conversion implementation](https://github.com/python/cpython/blob/60403a5409ff2c3f3b07dd2ca91a7a3e096839c7/Python/pytime.c)
- Go 1.24.0 wall and monotonic observation rules, normalization, and layout
  tokenization and formatting.
  [time.go](https://github.com/golang/go/blob/3901409b5d0fb7c85a3e6730a59943cc93b2835c/src/time/time.go) ·
  [format.go](https://github.com/golang/go/blob/3901409b5d0fb7c85a3e6730a59943cc93b2835c/src/time/format.go) ·
  [format_rfc3339.go](https://github.com/golang/go/blob/3901409b5d0fb7c85a3e6730a59943cc93b2835c/src/time/format_rfc3339.go)
