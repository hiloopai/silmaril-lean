# Bounded compact datetime text and signed packed dates

Import `Silmaril.Formats.PackedDateTime.Defs` for the executable profiles and
`Silmaril.Formats.PackedDateTime.Thms` for their laws. Both are Silmaril
profiles over the proleptic Gregorian calendar with astronomical year
numbering. Year 0 is 1 BCE and year −1 is 2 BCE.
[Gregorian model](../../../Silmaril/Numeric/Gregorian/Defs.lean)

## Compact `yymmddhhMM` local text

```abnf
compact = year month day hour minute
year    = 2digit
month   = 2digit
day     = 2digit
hour    = 2digit
minute  = 2digit
digit   = %x30-39
```

The grammar consumes the entire string. Each pair is fixed-width and includes
leading zeroes. The caller supplies the first full year `pivot` in 0 through
9900. The full year is the unique year in `[pivot, pivot + 100)` congruent to
`yy` modulo 100. For pivot 1969, `69` means 1969 and `68` means 2068.
For pivot 1970, `69` means 2069. There is no implicit pivot or clock lookup.

The expanded year, month and day must form a valid Gregorian date. The hour
is 00–23 and the minute is 00–59. All other input returns `none`, including
an out-of-range pivot, malformed width, non-ASCII digits, signs, whitespace,
delimiters or suffixes. Success gives the existing `ISO8601.LocalDateTime`
with seconds and nanoseconds zero. Rendering requires a valid pivot, a year
inside its window, and zero seconds and nanoseconds. It returns `none` for
all other readings. Local ticks are available through the existing reading
type. The text supplies no offset or time zone, so interpreting it as a UTC
instant requires additional information.
[Local datetime model](iso8601-calendar-profile.md)

The split for pivot 1969 agrees with the pinned CPython `%y` year rule.
The complete grammar, window parameter and validation policy belong to
this project. The profile makes no ISO 8601, RFC 3339, POSIX or Python parser
compatibility claim.

## Signed packed `YYYYMMDD` integers

The carrier is Lean `Int`. Its magnitude splits into a four-place year
magnitude, two-place month and two-place day, with implicit leading zeroes.
For a valid date the magnitude is
`10000 * abs(year) + 100 * month + day`. The sign applies to the whole
magnitude and is negative exactly for negative years. For example, `-10101`
means year −1, January 1, and `229` means year 0, February 29.

The encoder admits valid Gregorian dates in years −9999 through 9999.
The decoder rejects a magnitude of 100000000 or greater, a negative code
whose year field is zero, or invalid Gregorian fields. Zero is rejected
because its month and day are both zero. All failures return `none`.
The extreme accepted codes are −99991231 and 99991231, with gaps between
valid dates. An integer carries no original spelling, leading-zero count,
plus sign, or spelling of signed zero. This profile specifies no textual
packed-integer parser, binary layout, endianness, or runtime coercions.

The Parquet DATE bridge interprets each packed value through `CivilDate`
and the existing `DateInterop.ParquetDate` adapter. Every admitted packed
date fits the signed INT32 epoch-day count. The reverse bridge rejects dates
with years outside the packed range. For example, packed `19691231` maps to
Parquet DATE `-1`. Within year −1, packed `-10101` is numerically greater
than `-10102`, while the first date precedes the second in chronological
order. File admission and physical page encoding belong to the existing
Parquet modules. A compact reading's civil date is available via `.date`.
Using that projection for DATE discards its hour and minute.
[Scalar bridge](../databases/arrow-parquet-date.md) · [Parquet DATE reader](../databases/parquet-date-binding.md)

## Proofs and checks

The inverse relations quantify over every accepted text/reading pair at the
same pivot, every accepted packed integer/civil date pair and every successful
packed/Parquet DATE pair. The theorem header also states the rendering domain,
the civil encoding domain, the tight numeric bounds and where scalar Parquet
interop succeeds.
[Theorems](../../../Silmaril/Formats/PackedDateTime/Thms.lean) ·
[Executable vectors](../../../Silmaril/Formats/PackedDateTime/Tests.lean)

| External behavior | Pinned source | SHA-256 of source bytes |
| --- | --- | --- |
| `%y` values 00–68 map to 2000–2068 and 69–99 to 1969–1999 | [CPython 3.13.5, `Lib/_strptime.py`](https://github.com/python/cpython/blob/6cb20a219a860eaf687b2d968b41c480c7461909/Lib/_strptime.py#L476-L484) | `5f37a409d545797ab31bed744e7629a78ac65b45eb0f327a8ee8819c52d78f17` |
| DATE uses signed INT32 days from 1970-01-01 | [Parquet format 2.14.0, DATE](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/LogicalTypes.md#date) | `93c93aab76af82522609603950f2ed582dba96177c7c225e3cc2372e7b8e540e` |

```sh
targets='+Silmaril.Formats.PackedDateTime.Thms +Silmaril.Formats.PackedDateTime.Tests'
lake build --wfail $targets
make check CHECK_TARGETS="$targets"
```
