# W3C Date and Time Formats

This codec implements Wolf and Wicksteed's *Date and Time Formats*, the W3C
Note snapshot dated **27 August 1998**. The SHA-256 of the archived HTML
response is `8649e74e6960d732dbff7dc56fc16c71b7df0abbd7e58841f29767974c70f1cc`.
The Note describes a profile of ISO 8601:1988 and has W3C Note status.
[Archived W3C Note](https://www.w3.org/TR/1998/NOTE-datetime-19980827)

## Wire profile

| Source precision | Entire spelling |
| --- | --- |
| Year | `YYYY` |
| Month | `YYYY-MM` |
| Date | `YYYY-MM-DD` |
| Minute | `YYYY-MM-DDThh:mmTZD` |
| Second | `YYYY-MM-DDThh:mm:ssTZD` |
| Fraction | `YYYY-MM-DDThh:mm:ss.sTZD` |

The codec checks the literal separators and uppercase `T` and `Z`. Fields
are ASCII and fixed width except for `s`, which requires one or more digits.
The calendar uses the library's proleptic Gregorian validation and
astronomical year numbering for `0000` through `9999`. Hours run from
00 through 23 and minutes and seconds from 00 through 59. TZD is required
for each timed form. Numeric TZDs use the Note's `hh:mm` bounds with
either sign. The numeric offset is added to UTC to obtain the local
reading. The Note gives no special meaning to `-00:00`, so all three
zero-offset spellings observe the same offset and retain their distinct
source characters. The supported fragment is exactly the table above.
[Codec and admission](../../../Silmaril/Formats/W3CDateTime/Defs.lean)

## Choices for adopting specifications

`Context` chooses the supported granularities, whether to admit `Z` and
numeric TZDs, and a positive minimum and optional maximum count of
fractional digits. An absent maximum means unlimited. `Context.all` admits
both TZD forms and all six granularities, with every positive fractional
width. `Admits` states the source grammar and semantic checks independently
of the scanner. The parsing and rendering equivalences establish both
round trips. Rendering preserves source precision, trailing fractional
zeros and offset spelling.
[Public laws](../../../Silmaril/Formats/W3CDateTime/Thms.lean)

`ComparisonPolicy` is a separate application choice. `samePrecision`
requires equal granularity and fractional width. `byExtent` permits
cross-precision comparisons on a common axis. Date-only values denote
half-open Gregorian epoch-day spans. Timed minute values denote half-open
60-second spans on the nominal UTC axis. Second and fraction values denote
exact points on that axis. For example, February 2000 overlaps the year
2000, and `00:00:59.9Z` overlaps a minute starting at `00:00Z` on the same
date. An exact point at the exclusive end of a minute follows it. A
date-only value has no offset and compares with other civil spans only.
The Note delegates these choices to adopters.
[Checked policy examples](../../../Silmaril/Formats/W3CDateTime/Tests.lean)

## Interoperability

`observe` validates and projects source fields to Gregorian spans or
nominal UTC coordinates, relative to 1970-01-01 on a uniform 86,400-second
day scale. Offset normalization can cross midnight, a year boundary or
the epoch. `toUtcTicks` requires the explicit offset and second fields
of a complete point. It checks exact representability in the requested
seconds, milliseconds, microseconds or nanoseconds. A fraction such as
`.123456000000` projects exactly to microseconds, while
`.999999999001` is off the nanosecond grid. A successful tick conversion
forgets offset spelling and fractional digit count. The source value
remains available for lossless rendering. Existing tick conversions
also provide the separate signed payload range check.
[Public laws](../../../Silmaril/Formats/W3CDateTime/Thms.lean) · [Datetime contract](datetime-architecture.md)

Month text agrees with the existing ISO month decoder. Complete text
accepted by both codecs yields the same nominal UTC ticks as the existing
restricted ISO calendar decoder. The latter has additional restrictions on
fractional width and negative zero. Its UTC formatter is exercised on
the shared domain in the checked examples. The UTC-adjusted Parquet
TIMESTAMP scalar examples feed the exact point to the existing descriptor,
where its unit and signed payload range are checked.
[ISO calendar profile](iso8601-calendar-profile.md) · [ISO month profile](iso8601-month.md)

```sh
lake build --wfail +Silmaril.Formats.W3CDateTime.Tests
make check CHECK_TARGETS='+Silmaril.Formats.W3CDateTime.Tests'
```
