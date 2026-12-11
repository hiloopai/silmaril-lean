# POSIX `strftime` text profile

`Silmaril.Formats.PosixStrftime` models the character output of a subset of
`strftime`. `compile` turns format text into `Token`s. `render` takes tokens,
a broken-down civil reading, and an explicit context. `format` composes the
two operations. The format compiler consumes a pattern such as `%FT%T`.
Parsing formatted dates and the POSIX `strptime` interface are outside this
profile. [POSIX `strptime`]

## Source and syntax

- The Open Group and IEEE, *The Open Group Base Specifications*, Issue 8,
  IEEE Std 1003.1-2024 (POSIX.1-2024), `strftime`, Description, Application
  Usage, and Rationale. HTML SHA-256
  `6282dd46eb29cd397cd12dcdf7809fb433f4ae04bcb06b8f9d71ef0ba42a94a8`. [POSIX `strftime`]
- ISO/IEC JTC 1/SC 22/WG14, N1570, public C11 committee draft dated
  2011-04-12, §7.27.1 and §7.27.3.5 ¶2–8. SHA-256 of the PDF is
  `208969fec021e4f4ce87a1873765298c73e7bbb5209b1c5868967c7adfc8492e`. [N1570]

The accepted grammar is a sequence of ordinary characters (any Lean `Char`
except `%` and NUL) or `%` followed by one of the following codes. All the
listed directives occur in both POSIX.1-2024 and N1570.

| Directives | Output |
| --- | --- |
| `%Y`, `%m`, `%d`, `%F` | Four-digit year, two-digit month and day, or `YYYY-MM-DD` |
| `%H`, `%M`, `%S`, `%T` | Two-digit 24-hour clock fields, or `HH:MM:SS` |
| `%p` | The supplied AM/PM designation |
| `%z` | Signed `+hhmm` or `-hhmm` when the offset is available |
| `%Z` | The supplied zone name or abbreviation when available |
| `%%` | Literal `%` |

POSIX.1-2024 specifies `0` and `+` flags with a minimum field width for
`C`, `F`, `G`, and `Y` (such as `%04Y` and `%+13F`). It leaves results
unspecified for a lone flag or width, a width with another conversion, or a
flag or width combined with a modifier. N1570's grammar has no flag or field
width. This profile omits all flags, widths, and `E`/`O` modifiers, including
standardized combinations such as `%EY` and `%Od` and the POSIX `%Ob` and
`%OB`. It also omits other standardized conversions, including week and
ordinal fields, locale names and composite formats, and POSIX.1-2024 `%s`
(seconds since the Epoch as calculated by `mktime`, absent from N1570).
Spellings such as `%-d`, `%_d`, `%:z`, and `%f` are outside the pinned POSIX
syntax. `.outsideProfile` reports the first character after `%` without
classifying the rest of the specification. A trailing `%` and an embedded NUL
encountered by the compiler have their own errors.

## Rendering domain

- Every render checks the Gregorian calendar date, the clock (`0–23`,
  `0–59`, `0–60`), and the year (`1000–9999`), in that order. This applies
  even to empty or literal-only patterns. Bare `%F` has a portable four-digit
  spelling in these years. Smaller years can have implementation-dependent
  padding, and larger years require a separate spelling policy. Second 60 is
  rendered as `60` without checking a leap-second calendar.
- `Context.locale` carries the two NUL-free strings selected by `LC_TIME`
  for `%p`, including empty strings. `Locale.posix` supplies `AM` and `PM`,
  also the N1570 C-locale spellings.
- `Context.offset` is a selected whole-minute displacement east of UTC with
  magnitude below 24 hours. Zero prints `+0000`. `Context.zone` is a selected
  NUL-free label. Each absent field independently prints empty text. The
  caller resolves local civil fields, standard or daylight time, and zone
  availability before rendering. POSIX.1-2024 uses `tm_isdst` and
  `tm_gmtoff` for `%z` and lists `tm_isdst` and `tm_zone` for `%Z`. Its
  `TZ` and broken-down time provenance rules remain obligations at a C call
  site. N1570 lists `tm_isdst` for both conversions.
- The output is a Lean `String` without a C terminator. A byte comparison
  requires an encoding shared by the C call and the model. C buffer size,
  return counts, overlap, shift states, live locale or timezone state, and
  the `strftime_l` interface are outside the contract.

## Checked correspondences

`compile_eq_ok_iff` characterizes the accepted pattern text by the exact
spelling of its tokens. `format_date_eq` relates `%F` to `%Y-%m-%d`, and
`render_succeeds_iff` gives the render domain. `format_utc` starts with nominal
whole-second UTC ticks, splits them using `UnixRepresentation.CivilTime`, and
proves that `%FT%TZ` agrees with the existing extended UTC codec for
covered years. The `T` and `Z` are literal characters. The codec's own
`parse_format` theorem then recovers those ticks through the RFC 3339 profile.
`%z` writes compact offsets such as `+0545`. RFC 3339 uses a colon, as in
`+05:45`. [Extended UTC codec]

```sh
lake build --wfail +Silmaril.Formats.PosixStrftime.Tests
```

The Lean examples include the following C-locale comparisons. On glibc 2.41,
`localtime_r` selects the two local readings from 2024-02-29 07:08:09 UTC.
These are observations of one libc, with the corresponding outputs checked
in Lean for the supplied contexts.

```sh
cat > /tmp/strftime-profile.c <<'C'
#define _POSIX_C_SOURCE 200809L
#include <locale.h>
#include <stdio.h>
#include <time.h>

int main(void) {
    time_t instant = 1709190489;
    struct tm local;
    char text[80];
    if (!setlocale(LC_ALL, "C")) return 1;
    tzset();
    if (!localtime_r(&instant, &local)) return 1;
    if (!strftime(text, sizeof text, "%FT%T %z %Z %p %%", &local)) return 1;
    puts(text);
    return 0;
}
C
cc -std=c11 -Wall -Wextra -Werror /tmp/strftime-profile.c -o /tmp/strftime-profile
TZ='NPT-5:45' /tmp/strftime-profile  # 2024-02-29T12:53:09 +0545 NPT PM %
TZ='NST3:30' /tmp/strftime-profile  # 2024-02-29T03:38:09 -0330 NST AM %
```

[POSIX `strftime`]: https://pubs.opengroup.org/onlinepubs/9799919799/functions/strftime.html
[POSIX `strptime`]: https://pubs.opengroup.org/onlinepubs/9799919799/functions/strptime.html
[N1570]: https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf
[Extended UTC codec]: iso8601-utc-text.md
