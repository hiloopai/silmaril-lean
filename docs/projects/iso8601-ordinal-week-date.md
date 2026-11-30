# Four-digit ordinal and ISO week dates

`Silmaril.Formats.ISO8601.Date` implements four complete date-only forms.

| Date | Basic | Extended |
| --- | --- | --- |
| Ordinal | `YYYYDDD` | `YYYY-DDD` |
| Week | `YYYYWwwD` | `YYYY-Www-D` |

The `parseOrdinalDateWithStyle?`, `parseWeekDateWithStyle?`,
`renderOrdinalDateWithStyle?`, and `renderWeekDateWithStyle?` functions take
`DateStyle.basic` or `DateStyle.extended`. The entry points without
`WithStyle` select extended form. Each parser consumes the entire input,
requires the chosen separators throughout, and accepts only uppercase `W`
and fixed-width ASCII digits. Rendering emits the exact accepted spelling
for the selected style.

`YYYY` is an astronomical year from 0000 through 9999. `DDD` is a three-digit
ordinal from 001 through the last day of the year. `ww` is a two-digit week
from 01 through the last week of the week-year and `D` is one digit from
1 (Monday) through 7 (Sunday). Invalid fields, including ordinal 366 in a
common year and week 53 in a 52-week year, fail without rollover.

`Silmaril.Numeric.Gregorian.ISODate` supplies the proleptic Gregorian
chronology with unbounded integer years and signed epoch days relative to
1970-01-01. Ordinal 001 is January 1. Week 01 starts on the Monday of the
week containing January 4, so the week-year can differ from the civil year
around New Year. The four-digit bound applies to the rendered ordinal year
or week-year. Civil and epoch-day conversion use the numeric
`toEpochDay?`, `ofEpochDay`, `toCivil?`, and `ofCivil?` APIs directly.

## References and scope

The public grammar consulted was RFC 3339 (July 2002), informative
Appendix A, “ISO 8601 Collected ABNF,” specifically `date-fullyear`,
`date-yday`, `date-week`, `date-wday`, `datespec-yday` and
`datespec-week`. The appendix is based on ISO 8601:1988 and allows mixed
separators. This profile requires one separator style throughout. The
downloaded RFC plain text has SHA-256
`9ab2b8864a85dca73a88f49b0927bc7bc85f596926e4fd1890905777924e700a`.
[RFC 3339 Appendix A](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-A) ·
[Pinned RFC plain text](https://www.rfc-editor.org/rfc/rfc3339.txt)

The corresponding ISO editions are ISO 8601-1:2019 with Amendment 1:2022
and, for extensions, ISO 8601-2:2019. The ISO catalogue and preview
endpoints returned HTTP 403 during this work. The current normative full
texts were unavailable for review. The claims here are limited to the
four forms and Gregorian semantics above. Expanded or signed years,
reduced precision, truncation, date-times, offsets, and Part 2
representations are outside this codec.
[ISO 8601-1:2019](https://www.iso.org/standard/70907.html) ·
[Amendment 1:2022](https://www.iso.org/standard/81867.html) ·
[ISO 8601-2:2019](https://www.iso.org/standard/70908.html)

Durations and intervals are outside this codec. Years and months need a
calendar anchor and a rule for dates that do not exist in the target
month. Start/end, start/duration, and duration/end interval spellings also
need a policy for endpoint arithmetic and inclusion. A separate first
step could parse and render unsigned whole-day durations `PnD` as a day
count, leaving endpoint resolution for a later change. The public appendix
lists this duration form and all three interval spellings.
[RFC 3339 Appendix A, “Durations” and “Periods”](https://www.rfc-editor.org/rfc/rfc3339.html#appendix-A)

## Verification

The `Date.Thms` header proves exact text inversion and characterizes the
renderer domain. It also proves that a successful parse is Gregorian-valid
and characterizes parse-to-epoch-day and parse-to-civil conversion by
rendering the corresponding Gregorian date in the same style.

The independent oracle uses `datetime` from CPython 3.13.5 at commit
`6cb20a219a860eaf687b2d968b41c480c7461909`. The C source has SHA-256
`4f6a91c719ce0d4d6df39170d23753016f44b68a5f73fc661486a17436579802`.
The script uses `date.isocalendar` and `date.fromisocalendar` for week dates
and `date` arithmetic for ordinals. It checks lexical and semantic conversions
in both styles around week-year transitions and Gregorian century boundaries.
Lean fixtures cover year zero and signed epochs. CPython's civil date
years range from 1 through 9999.
[Pinned CPython source](https://github.com/python/cpython/blob/6cb20a219a860eaf687b2d968b41c480c7461909/Modules/_datetimemodule.c#L550-L623) ·
[CPython 3.13.5 datetime documentation](https://docs.python.org/release/3.13.5/library/datetime.html#datetime.date.isocalendar) ·
[PSF license](https://github.com/python/cpython/blob/6cb20a219a860eaf687b2d968b41c480c7461909/LICENSE)

```sh
lake build --wfail +Silmaril.Numeric.Gregorian.ISODate.Thms +Silmaril.Formats.ISO8601.Date.Thms +Silmaril.Formats.ISO8601.Date.Tests
make check CHECK_TARGETS='+Silmaril.Numeric.Gregorian.ISODate.Thms +Silmaril.Formats.ISO8601.Date.Thms +Silmaril.Formats.ISO8601.Date.Tests'
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Formats/ISO8601/Date/Tests.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/formats/iso8601-date/Axioms.lean
python3 tests/formats/iso8601-date/check-oracle.py
```
