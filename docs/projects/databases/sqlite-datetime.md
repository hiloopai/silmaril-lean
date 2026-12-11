# SQLite datetime source and coverage

The reference profile is SQLite 3.54.1 on Linux x86-64, with nominal Julian
milliseconds and explicit clock and local-time replies. The executable
[fixed-context fixture](../../../tests/formats/sqlite-datetime/README.md) records
native SQL outcomes and local-time calls. The [public seam](sqlite-datetime-seam.md)
describes the evaluator interfaces. The [landed ordered institution guide][ordered-guide]
describes the observation adapter. The [coverage matrix](#coverage-matrix)
records the reviewed implementations, tests and remaining obligations.

## Reference pin

The release source ID is
`2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.
This was the current official release on 2026-11-30. The Fossil raw artifact
and the official source bundle agree on `src/date.c`. The checked-in corpus
`sqlite3.c` agrees with the official amalgamation. Source references below
use split-source line numbers. Add 25757 for the corresponding lines in the
amalgamation's `date.c` section.
[Release](https://sqlite.org/releaselog/3_54_1.html) ·
[Fossil check-in](https://sqlite.org/src/info/555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76) ·
[Split date.c](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1) ·
[Corpus package](../../../corpus/sqlite/package.toml)

| Artifact | Verified SHA3-256 |
| --- | --- |
| [Amalgamation ZIP](https://sqlite.org/2026/sqlite-amalgamation-3540100.zip) | `92281c86e2957f9b9305890f9ac04204caa7b677cc868dc326d942689df28e30` |
| [Source ZIP](https://sqlite.org/2026/sqlite-src-3540100.zip) | `877c6f4996ce7adb368686bce21638de9e3d91534832ad3d9d119037d1bc22ad` |
| [Documentation ZIP](https://sqlite.org/2026/sqlite-doc-3540100.zip) | `6ea5c0eff56c7fb305ca85e820070eacd96da44ae9edfb04d4c82d909540297b` |
| `sqlite3.c` | `e2b869d3003b33c942b7dd7063604fbc53553e1b66609570df39b9b7b558ee81` |
| `src/date.c` | `7719f64947e718a38897af459259eeac1aeda7daf7b87860c4d37fc687101004` |

The native fixture uses GCC 14.2.0-19, glibc 2.41-12+deb13u4, SysV LP64,
signed 64-bit `time_t`, C 32-bit `int` and binary64 `double`. Its SQLite
build uses `-std=gnu11 -O2 -ffp-contract=off -fno-fast-math`,
`-DHAVE_LOCALTIME_R=1 -DSQLITE_THREADSAFE=1 -DSQLITE_OMIT_LOAD_EXTENSION=1`,
and links with `-lm -pthread`. The full datetime, floating-point and local-time
functions and the local-time test hook are enabled. The normal SQL function
arity limit in this build is 1000. The [runner](../../../tests/formats/sqlite-datetime/run.sh)
checks both used corpus inputs. The C probe checks the runtime source ID.
The [effects runner][effects-runner] uses `-O0` with the same floating-point
flags and tests the reentrant, static-buffer and omitted-localtime variants.
The native fixtures set `LC_ALL=C` and `TZ=UTC0` and supply test replies.

The [live datefunc page](https://sqlite.org/lang_datefunc.html) on 2026-11-30
had SHA-256 `b6258f658036027e7e89ee4b9af957c8ba55b2b8384328c2c2f62b273f2ae356`.
The release documentation ZIP's page had SHA-256
`4e8179554f5097120b8a484192806a7251711fc38421cf9530f3678602655d1f`.
The live page adds the guidance that floor or ceiling directly follow the
shift they resolve. Both list 29 modifiers. End-of and backward weekday
first appear in 3.54.0. The 3.54.1 source also fixes hour 24 handling. The
format-code table dates to 3.46.0. POSIX strftime, documented time-value
shapes, SQLite argument coercions and SQLite printf describe different layers
of the interface.
[3.54.0](https://sqlite.org/releaselog/3_54_0.html) ·
[Hour 24 fix](https://sqlite.org/src/info/69071e25ca) ·
[Core functions](https://sqlite.org/lang_corefunc.html) ·
[Determinism](https://sqlite.org/deterministic.html#special_case_processing_for_date_time_functions) ·
[VFS contract](https://sqlite.org/c3ref/vfs.html) ·
[Step API](https://sqlite.org/c3ref/step.html) ·
[SQLite printf](https://sqlite.org/printf.html) ·
[W3C datetime note](https://www.w3.org/TR/NOTE-datetime) ·
[POSIX strftime](https://pubs.opengroup.org/onlinepubs/9799919799/functions/strftime.html)

## Scalar API and admission

| Call | Interface and observable reply | Release sites |
| --- | --- | --- |
| `date([value, mods…])` | TEXT `YYYY-MM-DD`, signed extended outputs in the measured lower tail. | `date.c:1375–1405` |
| `time([value, mods…])` | TEXT `HH:MM:SS`, or `HH:MM:SS.SSS` with subsecond flag. Without it the renderer truncates the saved seconds field. | `date.c:1333–1368` |
| `datetime([value, mods…])` | TEXT date and time joined by a space, with three decimals under subsec. Negative year gets its own sign before four digits. | `date.c:1273–1326` |
| `julianday([value, mods…])` | REAL, binary64 `iJD / 86400000.0`. | `date.c:1234–1244` |
| `unixepoch([value, mods…])` | INTEGER `iJD / 1000 - 210866760000`, or REAL `(iJD - 210866760000000) / 1000.0` under subsec. The integer expression floors the nominal Unix seconds for pre-epoch fractional instants because iJD is nonnegative. | `date.c:1252–1266` |
| `strftime(format [, value, mods…])` | TEXT from the admitted format. A supplied format alone uses now. Zero arguments are accepted by the variadic registration and return NULL. NULL format short-circuits evaluation of the time-value. | `date.c:1416–1649,1890` |
| `timediff(A,B)` | TEXT displacement applied to B to reach A, sign followed by `YYYY-MM-DD HH:MM:SS.SSS`. Equal instants yield positive zero. Separate forward/backward year/month reductions and residual iJD, with sign-specific month adjustment loops. Fixed arity 2 at prepare, no modifiers, default numeric JD semantics. The shared admission path accepts explicit `now` and `subsec` here. Output year width is a minimum of four digits. | `date.c:1695–1784,1891` |

All six variadics use `PURE_DATE` and `nArg=-1`. SQL function lookup is case-insensitive.
First time-value types INTEGER and REAL take `sqlite3_value_double` directly, including
conversion of signed 64-bit integers. TEXT and BLOB reach `sqlite3_value_text`, with SQLite
UTF-8 conversion, byte materialization and C-string end semantics. SQL NULL or
pointer-as-NULL returns NULL. Every modifier and the format also use `sqlite3_value_text`,
including INTEGER/REAL-to-text conversion. The public SQL/C boundary maps NaN to NULL and
may carry signed zero and infinities. Test via `sqlite3_bind_*` as well as SQL literals to
avoid accidentally testing SQL lexer or affinity. Include BLOBs made of ASCII
date/modifier/format bytes, UTF-16LE/BE, invalid UTF, embedded zero, ordinary NULL, signed
zero, NaN, infinity and I64 endpoints. The fixture measured NUL suffix truncation, ASCII
BLOB acceptance and numeric format coercion. It uses SQL literals for its existing rows.
[Pinned
`date.c`](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1184)
· [SQLite value readers](https://sqlite.org/c3ref/value_blob.html) ·
[Binding](https://sqlite.org/c3ref/bind_blob.html)

Malformed text, unsupported substitution, wrong modifier position, invalid or out-of-range
arithmetic and explicit NULL yield SQL NULL in the ordinary date parser. Arity failure for
`timediff` is a prepare error (including 0/1/3 arguments), and excessive arity fails at SQL
admission. Explicit local-time callback failure yields `SQLITE_ERROR`, message `local time
unavailable`. A prohibited dynamic branch in `OP_PureFunc` yields `SQLITE_ERROR` with the
function and schema context. Treat OOM, output cap (`SQLITE_TOOBIG` through the strftime
accumulator), SQLite text conversion failure and other engine resource behavior at the
adapter boundary. The default value for an omitted time-value is now, distinct from an
explicitly passed SQL NULL. Some guards short-circuit before a later argument or unsupported
format is examined, so record evaluation order with the trace.
[Determinism](https://sqlite.org/deterministic.html#special_case_processing_for_date_time_functions)
· [Date
parser](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1184)

### Time-value coverage and iJD

| Documented inputs | Source and cases |
| --- | --- |
| 1 `YYYY-MM-DD` | `getDigits` and `parseYyyyMmDd`, `date.c:112–148,347–390`. Fixed 4/2/2 digits, optional leading minus in source, month 01–12, day 01–31. Try year 0000, negative year, leap 1900/2000, pre-reform 1582-10-05, day 00/32, and invalid calendar dates that spill. |
| 2–4 `YYYY-MM-DD HH:MM`, `…:SS`, `…:SS.SSS` | `date.c:207–244,347–390`. Try midnight, fractional precision 1/2/3/4+, missing digit after dot, minute/second 60, exact and nonzero 24:00, and day rollover including year 9999. |
| 5–7 `YYYY-MM-DDTHH:MM`, `…:SS`, `…:SS.SSS` | Same scanner. Source consumes a run of ASCII whitespace and uppercase `T`, including no separator, repeated T, and some date-only trailing separators. Lowercase `t` fails. Keep these in source-compatibility fixtures. |
| 8–10 `HH:MM`, `HH:MM:SS`, `HH:MM:SS.SSS` | `date.c:207–244,261–303`. Defaults to 2000-01-01. Exact `24:00` changes the fallback day to January 2. In combined date/time input, rollover is computed before applying a leading negative year, which gives the observed `-0002-01-01` from `-0001-12-31 24:00`. |
| Zone suffix on 2–10 | `date.c:166–198,292–301`. `Z` or `z`, signed `HH:MM` with hour up to 14 and minute up to 59. Optional surrounding ASCII whitespace at the suffix, one suffix only. Subtract nonzero offset and invalidate fields. Explicit zero (`Z`, `±00:00`) sets known UTC without arithmetic. No suffix leaves provenance unknown. Test sign, day crossover, timezone limit, 00:00 vs absent, no seconds, no double suffix. |
| 11 `now`, omitted time-value, and leading `subsec`/`subsecond` | `date.c:400–410,444–465,1193–1197`. Case-insensitive keywords as complete C strings. Leading subsec implicitly reads now and sets `useSubsec`. Track actual VFS call and purity. |
| 12 numeric JD | `date.c:419–425,444–456,1198–1205`, `util.c:787–990`. Signed binary64, C locale-independent decimal with optional ASCII whitespace and exponent, one decimal point, full-consumption result required. Source significand handling uses a bounded unsigned accumulator and a staged decimal converter. Modifiers can reinterpret as nominal Unix seconds. Exercise text vs native numeric, digits and exponent endpoints, malformed exponent, whitespace, subnormals, signed zero and overflow. |

`DateTime` (`date.c:66–82`) carries `iJD`, raw numeric or seconds payload `s`, YMD/HMS/tz,
independent `validJD/validYMD/validHMS`, `nFloor`, `rawS/isError/useSubsec/isUtc/isLocal`. A
single canonical timestamp would lose observable cached-field behavior. Use a bounded final
iJD projection and explicit intermediate fields. `datetimeError` clears the full struct and
sets error, while `clearYMD_HMS_TZ` only invalidates the two field caches and clears the
timezone. Bare one-argument calls invalidate cached YMD if day >28 to normalize spill.
Several modifier paths clear caches, while `subsec` only toggles a flag. This yields
observed `date('2023-02-31') = '2023-03-03'` and `date('2023-02-31','subsec') =
'2023-02-31'`. [State, conversion and
validation](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=66)

`iJD` is a signed 64-bit count of ms since Gregorian astronomical JD 0 at `-4713-11-24
12:00:00`. Midnight relative to Gregorian Unix epoch day `d` is `210866760000000 +
86400000*d`. The core check is inclusive `[0,464269060799999]`, ending at `9999-12-31
23:59:59.999`. C calendar computation rejects raw year less than -4713 or greater than 9999,
with the final grid enforcing the first noon. Inverse day uses the half-day offset. Public
caveats specify behavior from year 0000 to 9999-12-31 23:59:59 and leave results outside
undefined. Those caveats coexist with explicit `auto` lower-tail wording and release
behavior accepting many negative years and JD 0. Treat that tail as pinned observations with
its own tests. Distinguish JD elapsed-day coordinate from the proleptic **Julian calendar**.
[Datefunc caveats](https://sqlite.org/lang_datefunc.html#caveats_and_bugs) · [C grid and
inverse](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=261)

Raw JD parser uses `0 <= r < 5373484.5` and C cast after `(r * 86400000.0) + 0.5`. Even a
value just below the cut can round to the first invalid iJD, as observed for
`5373484.499999999`. `unixepoch` first calculates `r = s * 1000.0 + 210866760000000.0`,
checks `0 <= r < 464269060800000.0`, then casts after adding 0.5. Final iJD admission still
applies. Maintain binary64 operation order and compare output bits. A single exact-rational
nearest-millisecond expression needs a source-equivalence proof on the required domain. All
valid iJD integers fit within the exact integer part of binary64. Include `nextafter`
neighbors of both cuts, decimal ties, one-millisecond offsets and the pre-epoch integer
fallback. [Raw JD and modifier
branches](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=419)

Civil fractions accumulate decimal digits with binary64 numerator and scale, divide, cap
above `0.999`, then add to seconds. `computeJD` rounds with `(int64)(s*1000+0.5)`. Cached
seconds can be rendered directly until invalidated. In particular the documented “first
three digits are significant” is an approximate precision description. The probe measured
`.1236 → .124` under subsec and `.9999 → .999`. Very long fractions can overflow the
separate accumulators and reach an undefined C float-to-integer cast. Give the Lean function
an explicit admission policy for such cases and report the excluded undefined domain. Test a
finite long-fraction regime and compare against an instrumented native build for overflow
classification. [Fraction
parser](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=207)
· [Output precision](https://sqlite.org/lang_datefunc.html#subsec)

### Modifier coverage

Modifiers run left to right, indexed from 1 after the value. Each row includes both
documented and source-profile cases.

| Doc # and spelling | C site and coverage |
| --- | --- |
| 1–6 `NNN days/hours/minutes/seconds/months/years` (singular accepted) | `date.c:691–703,1024–1047,1118–1166`. Optional sign, decimal and source exponent recognition, case-insensitive names, SQLite whitespace after number. Fixed units scale after the first multiplication by 1000.0 and round by sign-dependent ±0.5 before C truncation. Strict absolute limits after C widens the binary32 table to binary64 are seconds `464269992787968`, minutes `7737900007424`, hours `128969998336`, days `5373485`, months `176546`, years `14713`. The initial byte must be a sign or digit (`+.5 days` is admitted, `.5 days` is rejected). These are modifier admission limits. The final iJD range is checked separately. Integer month/year shifts adjust the calendar, then the fraction uses 30/365 nominal days. Test negative half-ms, `+1.5 months`, `-0.5 years`, exact and adjacent limits, singular/plural, applied order and tail whitespace. |
| 7–9 `[±]HH:MM`, `…:SS`, `…:SS.SSS` | `date.c:1094–1116`, shared `parseHhMmSs`. Compute an auxiliary iJD, subtract half a day, take its C remainder by a day, apply the outer sign. Exact `+24:00` is a no-op here. Try absent sign, positive/negative fractional time, invalid fields, optional source suffix and offset-induced day wrap. |
| 10–13 `±YYYY-MM-DD`, optionally space and `HH:MM`/`HH:MM:SS`/`HH:MM:SS.SSS` | `date.c:1048–1116`. Sign mandatory. Accepts four and source-supported five year digits (bounded by 14712), months 00–11 and days 00–30. Year/month recombine before computing overflow, then apply signed day count and clock part. Test each length, missing sign, bounds, whitespace, positive/negative application and timediff replay. |
| 14 `ceiling`, 15 `floor` | `date.c:308–333,778–791,837–849`. Default drift rolls forward, floor subtracts `nFloor` days, ceiling clears debt. Floor preserves `nFloor` at its own branch, so repeated and intervening modifier cases are release traces with live documentation leaving intervening behavior undefined. Test baseline Feb 29 + year, Jan 31 + month, an already invalid day, opposite order and optional fraction. |
| 16–18 `start of month/year/day` | `date.c:968–1010`. Reset HMS and timezone, choose the corresponding first day. Test winter/summer, timezone normalization and range on the first JD day. `start of week` occurs only in a stale C comment and is rejected. |
| 19–21 `end of month/year/day` | `date.c:794–835`. Set HMS to 23:59:59.999. Month takes the next month's first day, then subtracts a day. This makes `end of month` fail on December 9999 in this release, while `end of year` and a valid final day succeed. Test every branch, leap century, year crossover and this upper endpoint. |
| 22 `weekday N` | `date.c:936–966`. Decimal must convert to an integer in -6…6, Sunday 0. Same day stays fixed. Implementation checks for any `-` in the numeric tail after converting, so `-0` differs from `+0` and `1e-0` can select backward. Test all weekdays, both directions, fractions/out-of-range, both signed zeros, and cross-month. |
| 23 `unixepoch`, 24 `julianday`, 25 `auto` | `date.c:710–722,764–775,852–868,885–901`. First modifier only. `unixepoch` requires raw numeric input. `julianday` also requires JD admission. `auto` preserves valid JD and resolves other raw numbers in inclusive `[-210866760000,253402300799]` as Unix seconds. Non-numeric ISO inputs pass unchanged under auto. A value in the overlapping first ~63 days of 1970 is treated as JD. Probe checks 0, both cutoffs, out-of-position NULL, `253402300799.5` failing auto and succeeding unixepoch, and the upper JD cut treated as Unix time under auto. Documented misplaced unixepoch is undefined, while this release yields NULL. |
| 26 `localtime`, 27 `utc` | `date.c:548–681,870–883,903–933`. Conditional compilation, dynamic/purity guard, ordered oracle calls as detailed below. |
| 28 `subsec`, 29 `subsecond` | `date.c:459–463,983–989`. Set sticky output flag in normal usage, affect time/datetime/unixepoch/strftime %s and accept leading implicit now. Actual SQLite uses ASCII case-insensitive comparisons for names. The datefunc error example saying `SUBSECOND` is rejected contradicts both source and the native observation. Test it and two spaces in `end  of day` (rejected). Needed trace case is subsec before actual `utc` conversion, which clears the flag as part of resetting the struct. |

The general date parser accepts Gregorian civil values, normalizes only as the release path
requires, and can carry original offset knowledge independently of whether it has recomputed
the fields. Guard physical/civil input equivalences on cache and provenance conditions.
[Modifier docs](https://sqlite.org/lang_datefunc.html#modifiers) · [Modifier
source](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=754)

### Format-code coverage

The following partitions the exact documented switch in `date.c:1514–1643`. Use literal
passthrough and scan C-string bytes. Escapes, unknown codes and final unpaired percent have
dedicated tests.

| Codes | Release observation and suggested test |
| --- | --- |
| `%d %e %F %m %Y` | Calendar day/month/year, `%e` space pads to width 2, `%F` writes minimum-width signed integer year. Compare days 1/10, negative year and invalid day with versus without a cache-clearing modifier. |
| `%H %I %k %l %M %p %P %R %S %T` | 24-hour and 12-hour time, with `%k %l` space-padding. `%I/%l` map midnight to 12 and display noon as 12. `%p/%P` ASCII AM/PM, `%R` minute precision, `%S/%T` truncate seconds. Test midnight, 03:04, noon, 13h, 23:59:59.999, normalized 24:00 and subsec. |
| `%f %s %J` | `%f` emits SQLite printf `%06.3f`, clamped at 59.999. `%s` writes INTEGER as decimal or `%.3f` for subsec, `%J` uses `%.16g` of the REAL JD. Test negative zero in external representation, before/after epoch, `%J` one-ULP round-trip loss, and scientific notation. Use SQLite `printf.c:545+` and `util.c` numeric formatting helpers. |
| `%j %U %W %u %w` | Ordinal starts at 001, week 01 starts first Sunday/Monday, weekday numbering Monday 1/Sunday 7 or Sunday 0. `daysAfterJan01` and weekday helpers at 1416–1452. Test leap day, Jan 1, first Sunday/Monday, Dec 31 and JD 0. |
| `%G %g %V` | Move to Thursday of the same week, compute ISO year, last two digits and week. Use source-equivalent arithmetic over ordinary ISO dates. Inspect range edges when the Thursday moves outside the valid JD grid. Test New Year ISO crossover (2021-01-03 has `2020/20/53`) and signed negative years. |
| `%%` and unmatched `%` | Literal percent for `%%`. Unsupported `%Q`, POSIX locale codes such as `%A`, and dangling percent return NULL. Test empty format, ASCII/NUL BLOB and NULL. |

The datefunc equivalence table is reliable on the common ordinary whole-second domain.
Subsec changes output types/shape, and negative-year sign padding distinguishes
`date('-0001-01-01')` from `strftime('%F','-0001-01-01')` in the release. The SQLite code
set has 27 entries including `%%`. This is distinct from the C/POSIX set. [Format
table](https://sqlite.org/lang_datefunc.html#strftm) · [C
formatter](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1487)
· [SQLite printf](https://sqlite.org/printf.html)

## Clock, statement boundaries and local-time observations

**Now is a VFS read.** `setDateTimeToCurrent` asks `sqlite3StmtCurrentTime` for iJD and
accepts positive values, marks known UTC, clears YMD/HMS/TZ and preserves a set subsec flag.
`isDate` takes an early return for omitted values, while explicit `now` continues through
final Julian range validation. Keep the ordinary VFS fixture in range and characterize
invalid/oversized synthetic replies separately. The cached VDBE value uses zero as a
sentinel. A failed call zeros the cache and returns NULL for that read, so a subsequent read
can retry. A successful zero also retries. A negative value fails the positive guard. With
`SQLITE_ENABLE_STAT4`, the no-VDBE branch uses a call-local cache. The per-VDBE cache resets
at entry to VDBE execution, and the external guarantee is per `sqlite3_step()`. This
resolves the broader “same run of a single prepared statement” wording above
`sqlite3StmtCurrentTime`. In the probe the 3-row constant expression used one sample total,
while the row-dependent expression used one per row (`2.123, 3.123, 4.123`), shared by two
callee invocations per row. A reset gets a new sample. Test laziness when no dynamic branch
executes, and use row-dependent expressions to force new evaluations. [VDBE
entry](https://sqlite.org/src/file?name=src/vdbe.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=956)
· [Statement
cache](https://sqlite.org/src/file?name=src/vdbeapi.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=1173)
· [Step guarantee](https://sqlite.org/lang_datefunc.html#tmval)

**VFS dispatch.** Use the connection VFS. For `iVersion >= 2` and a non-NULL method, call
`xCurrentTimeInt64` (iJD). Otherwise call `xCurrentTime` (binary64 JD), convert with
`sqlite3RealToI64(r * 86400000.0)` and propagate the status. Errors from an installed int64
method do not trigger the legacy fallback. Default Unix gets wall time via `gettimeofday`
and truncates microseconds to milliseconds, with platform switches for `time`/VxWorks.
Windows adds the 1601 FILETIME epoch after dividing 100 ns ticks by 10000. The fixture uses
an injected VFS for both paths. Include tests distinguishing truncation from rounding and a
v2 VFS with the int64 function pointer null. `CURRENT_DATE`, `CURRENT_TIME` and
`CURRENT_TIMESTAMP` are zero-argument SQL keyword forms delegating to the same three
renderers in the full build, so include them in the runtime adapter and cache checks. [VFS
contract](https://sqlite.org/c3ref/vfs.html) · [Dispatch
`os.c:290`](https://sqlite.org/src/file?name=src/os.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=290)
· [Unix
`os_unix.c:7196`](https://sqlite.org/src/file?name=src/os_unix.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=7196)
· [Windows
`os_win.c:5153`](https://sqlite.org/src/file?name=src/os_win.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=5153)

**Purity.** `PURE_DATE` is the special registration that allows ordinary deterministic
arguments and checks dynamic uses at runtime. Model `OP_Function` or `OP_PureFunc` plus
CHECK/generated-column/index context explicitly. Omitted time, explicit now, leading subsec
and localtime/utc reach `sqlite3NotPureFunc`, even if localtime/utc would be redundant
because of provenance. The pure call must raise the actual error before doing the effect. An
ordinary trailing subsec is a formatting flag. Include valid fixed expression index and
prohibited dynamic bind values on data modification.
[`sqliteInt.h:2199`](https://sqlite.org/src/file?name=src/sqliteInt.h&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=2199)
·
[`vdbeaux.c:5593`](https://sqlite.org/src/file?name=src/vdbeaux.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=5593)

| Component | Required trace and invariants |
| --- | --- |
| `localtime` and `osLocaltime` | If flagged local, skip the local conversion after the purity check. Otherwise compute iJD, call the oracle with whole nominal Unix seconds using `iJD/1000 - 210866760000`, then copy reply year/month/day/hour/min/sec and original millisecond remainder. Clear raw numeric/tz and invalidate JD. Mark local, clear UTC. The C branches use mutex-guarded `localtime`, `localtime_r`, or `localtime_s`; the reference is `localtime_r`. Expose the callback error and message. |
| Equivalent-year path | Direct at inclusive iJD `[210866760000000,213014145600000]` (1970-01-01 00:00:00 to 2038-01-18 00:00:00 as the exact implementation threshold). Outside it, let `mappedYear = 2000 + C_remainder(Y,4)` (1997–2003), compute the input's remapped Unix seconds, invoke the same oracle, and subtract the mapping difference from the returned year. The rule preserves the source's signed remainder and possible calendar normalization. It is a heuristic, so carry original date, mapped year, delta, chosen whole seconds and success/failure in the conformance trace. Test the threshold and adjacent milliseconds, pre-epoch and far future, negative years, mapped leap day and local year rollover. |
| `utc` | If known UTC, skip the inverse after the purity check, including for explicit Z, signed zero offset or normalized nonzero offset. Otherwise set guess to original local iJD. Up to four times, subtract the previous error from guess, run the forward conversion on a fresh state, recompute its iJD, and set error to forward result minus original. Stop on zero or on reaching the cap. Return the last **queried** guess even if it did not converge. A failed oracle call aborts with SQL error. Successful conversion clears the old state (including subsec and floor debt) and marks valid JD/known UTC. An already-known UTC no-op preserves the other state. |
| Data model | Use a deterministic scripted reply stream for tests, or a pure oracle described by support and policy. Event records should contain raw iJD, seconds asked, mapping delta, result/failure, iteration/guess/error, and prior/resulting provenance, with a separate clock sequence and cache events. Treat `tm_isdst`, offset/zone names and historical confidence as provider evidence. `date.c` reads only the `tm` fields used to make the calendar reading, ignoring `tm_isdst` as a direct output. |

The alternate callback hook is `SQLITE_TESTCTRL_LOCALTIME_FAULT` 2 in `main.c:4570`.
Upstream `date.test` uses an alternate with ±30-minute offsets by Unix-day parity. This
supplies a gap, a fold, historical and future remapping, and a controlled failure. The probe
reproduces the gap's four ordered calls `972778200, 972776400, 972780000, 972776400` and
result `2000-10-28 23:40:00`. The fold used `1644538500, 1644540300` and returned
`2022-02-11 00:45:00`. Both branches returned `local time unavailable` at the injected
failing second. The source's inverse behavior on ambiguous or nonexistent wall time is an
algorithmic observation. The documented UTC/local-civil preconditions still govern uses of `localtime`
and `utc`. A general inverse policy needs separate assumptions. [Local-time
source](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=582)
· [UTC
inverse](https://sqlite.org/src/file?name=src/date.c&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=904)
· [Pinned test
alternate](https://sqlite.org/src/file?name=test/date.test&ci=555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76&ln=284)

## Historical rules and signed leaps

The SQLite date page warns that non-Vista Windows platforms could apply one DST rule set
retroactively and that Vista could use two. It illustrates older CRT behavior with US rules
from 2007 and cites the 1986 change. SQLite 3.54.0 dropped pre-Vista support. The warning
motivates historical fixtures but does not establish transition dates, coverage of
contemporary Windows versions, the behavior of a given UCRT/MSVCRT build,
aliases/territories, exact platform data, or a general historical error bound. Even if the
platform has historical data, Windows or Linux, SQLite intentionally sends a substitute year
outside its direct interval. The hard SQLite requirement is the oracle interaction and its
configured response. [SQLite
caveats](https://sqlite.org/lang_datefunc.html#caveats_and_bugs) · [3.54.0 Windows
change](https://sqlite.org/releaselog/3_54_0.html) · [Microsoft CRT
localtime](https://learn.microsoft.com/en-us/cpp/c-runtime-library/reference/localtime-localtime32-localtime64)

- **Primary legal rule candidates.** The [Uniform Time Act of 1966, Pub. L. 89-387, 80 Stat. 107](https://www.govinfo.gov/content/pkg/STATUTE-80/pdf/STATUTE-80-Pg107.pdf), the [Emergency Daylight Saving Time Energy Conservation Act of 1973, Pub. L. 93-182, 87 Stat. 707](https://www.govinfo.gov/content/pkg/STATUTE-87/pdf/STATUTE-87-Pg707.pdf) and its 1974 amendment, [Pub. L. 99-359 §2, 100 Stat. 764](https://www.govinfo.gov/content/pkg/STATUTE-100/pdf/STATUTE-100-Pg764.pdf) (1986 enactment, first applied in 1987), and [Energy Policy Act of 2005, Pub. L. 109-58 §110](https://www.govinfo.gov/content/pkg/PLAW-109publ58/pdf/PLAW-109publ58.pdf) (expanded US dates effective in 2007) establish federal rule changes. State and territorial exceptions, historical local laws, emergency exceptions and effective dates still need coverage for a specific place. [15 USC 260a and amendment notes](https://www.govinfo.gov/content/pkg/USCODE-2023-title15/html/USCODE-2023-title15-chap6-subchapIX-sec260a.htm)
- **Primary platform data candidates.** For Windows, use the exact OS build/KB and CRT, exported per-zone `Dynamic DST` year records and registry zone ID, plus yearly SDK/API observations and a CRT execution record. Querying `GetTimeZoneInformationForYear` is evidence for that API and build. To attribute a result to SQLite's CRT call, measure the call path with the same runtime and `TZ` configuration. Microsoft update packages and time-zone support documentation are provenance. For Linux, pin the IANA source archive (current 2026f SHA-256 `01b4a91cec5167ed48c11e8ab78f2048cead78ce94b0cafcad0ae8c5a3044d3d`), `zic`/distribution version and options, exact TZif bytes, and glibc version. IANA `northamerica`/regional sources, `backward` and potentially `backzone` are the source of that implementation's rules and citations. IANA pre-1970 coverage varies, and law, compiled data and CRT behavior are different evidence. [Windows dynamic zone API](https://learn.microsoft.com/en-us/windows/win32/api/timezoneapi/nf-timezoneapi-getdynamictimezoneinformation) · [Windows yearly API](https://learn.microsoft.com/en-us/windows/win32/api/timezoneapi/nf-timezoneapi-gettimezoneinformationforyear) · [Windows DST support](https://learn.microsoft.com/en-us/troubleshoot/windows-client/system-management-components/daylight-saving-time-help-support) · [IANA archive](https://data.iana.org/time-zones/releases/tzdata2026f.tar.gz) · [IANA theory and scope](https://data.iana.org/time-zones/tzdb/theory.html)

**Signed leap bounds are a separate theorem family.** This SQLite profile treats days as
86,400 nominal seconds and its text time parser rejects second 60. It has no leap input, TAI
output or physical elapsed-time promise. If a later bridge chooses a supported UTC↔TAI
signed schedule, main already proves `dayLength_bounds` (86,399 to 86,401 seconds),
sharp-map positive/negative fiber results, and discrepancy/smear laws. With endpoints on a
stated sharp-clock convention and within the schedule coverage, physical minus nominal
elapsed seconds equals the signed change in TAI−UTC across the endpoints. Its absolute value
is at most the count of crossed unit signed adjustments, and can be smaller because of
cancellation. A fixed global ±1 bound requires a separate one-event or offset-difference
hypothesis. Future announcements, overlap/smear rules and epochs need their own pins and
bounds. Use IERS Bulletin C or a verified published leap table for event support, including
its expiry. No leap-track PR is a hard import for SQLite's nominal implementation. [Main
UnixClock
laws](https://github.com/hiloopai/silmaril-lean/blob/102e73d00872cfae519e7a409e6ad89859effa2a/Silmaril/Numeric/UnixClock/Thms.lean)
· [Main support and pinned IERS
schedule](https://github.com/hiloopai/silmaril-lean/blob/102e73d00872cfae519e7a409e6ad89859effa2a/docs/projects/unix-clock.md)
· [IERS Bulletin C](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.dat)

Under the two explicit Eastern Windows profiles, the 2006 single-rule
observation is one hour ahead of New York over UTC half-open windows
`[2006-03-12 07:00, 2006-04-02 07:00)` and
`[2006-10-29 06:00, 2006-11-05 06:00)`. The Vista row agrees there. The
1987-through-direct-endpoint agreement theorem concerns the Vista profile and
its assumed endpoint-row reuse. The actual local-time provider and SQLite's
mapped-year branch can select different rules. [Windows proof scope](sqlite-windows-dst.md#proof-and-regression-scope)

## Upstream tests

The test paths below are from the Fossil check-in identified above, with Fossil manifest
artifact IDs. The first eight ran against the source-tree `testfixture` with 69,173 checks
passing. The harness includes SQLite test hooks. Its configuration is separate from the
direct-amalgamation C probe.

| Pinned path | Fossil artifact ID | Result and intended use |
| --- | --- | --- |
| [`test/date.test`](https://sqlite.org/src/info/e71d1c3640a6d1a59a8ea94b52dbe934ecaaeecd9e9db73ee1d10d27a5a6aece) | `e71d1c3640a6d1a59a8ea94b52dbe934ecaaeecd9e9db73ee1d10d27a5a6aece` | 0/1,749 errors. Basic APIs and modifier/error sequences, offsets, scripted local time §6, fixed clock, statement consistency, floor/ceiling §19, fractional clamp §20, signed weekday §21, end-of §22, hour 24 §23. |
| [`test/date2.test`](https://sqlite.org/src/info/7e12ec14aaf4d5e6294b4ba140445b0eca06ea50062a9c3a69c4ee13d0b6f8b1) | `7e12ec14aaf4d5e6294b4ba140445b0eca06ea50062a9c3a69c4ee13d0b6f8b1` | 0/30. Determinism and CHECK/index/generated-column cases. |
| [`test/date3.test`](https://sqlite.org/src/info/a1b77abf05c6772fe5ca2337cac1398892f2a41e62bce7e6be0f4a08a0e64ae5) | `a1b77abf05c6772fe5ca2337cac1398892f2a41e62bce7e6be0f4a08a0e64ae5` | 0/127. Numeric modes, ordering, range and early-1970 ambiguity. |
| [`test/date4.test`](https://sqlite.org/src/info/b5ad22baf7394e008ac59383840159daedd45be31dcf74a3b2450ec0e28955ce) | `b5ad22baf7394e008ac59383840159daedd45be31dcf74a3b2450ec0e28955ce` | 0/24,860. Compatible format subset compared with libc over a long epoch series. |
| [`test/date5.test`](https://sqlite.org/src/info/14ba189bc4d03efc371dd5302e035764f6633355a3e13acb4a45e7b33530231e) | `14ba189bc4d03efc371dd5302e035764f6633355a3e13acb4a45e7b33530231e` | 0/875. Early calendar/leap and Julian day cross-checks. |
| [`test/timediff1.test`](https://sqlite.org/src/info/d982b2b5f1b22f58380c5db94ea5b17518d50ad0c55583cf0ecfa0b176e20888) | `d982b2b5f1b22f58380c5db94ea5b17518d50ad0c55583cf0ecfa0b176e20888` | 0/1,521. Both difference directions, month/year overflow, ranges, reapplication and partial structured modifiers. |
| [`test/atof1.test`](https://sqlite.org/src/info/bd21c4a0e718ab1470de07a2a79f2544d7903be34feebcc80de04beee4807b00) | `bd21c4a0e718ab1470de07a2a79f2544d7903be34feebcc80de04beee4807b00` | 0/40,006. Broader SQLite decimal-to-binary64 conversion. |
| [`test/atof2.test`](https://sqlite.org/src/info/12912add57230495450e2fc94cb8ad1c9f3277f8843a3bc27079cae45c9782a1) | `12912add57230495450e2fc94cb8ad1c9f3277f8843a3bc27079cae45c9782a1` | 0/5. Focused conversion regressions. |
| [`test/indexexpr1.test`](https://sqlite.org/src/info/1eea1b54fe65857354f0a90a7b8a5a4f759306759d7157043aa1a0fe5884ec07), [`test/tkt2192.test`](https://sqlite.org/src/info/ff40157e5f42e65f844255d220fc6b290470942f) | `1eea1b54fe65857354f0a90a7b8a5a4f759306759d7157043aa1a0fe5884ec07`, `ff40157e5f42e65f844255d220fc6b290470942f` | Supplemental expression-index and historical calendar regression inputs. Additional coverage target. |
| [`test/malloc8.test`](https://sqlite.org/src/info/9b7a3f8cb9cf0b12fff566e80a980b1767bd961d), [`test/mallocB.test`](https://sqlite.org/src/info/bc475ab850cda896142ab935bbfbc74c24e51ed6), [`test/sqllimits1.test`](https://sqlite.org/src/info/95dcc54332b5fdb00036876d1d98e91d22f4ea0f3b6c076ee8106bd157390977) | `9b7a3f8cb9cf0b12fff566e80a980b1767bd961d`, `bc475ab850cda896142ab935bbfbc74c24e51ed6`, `95dcc54332b5fdb00036876d1d98e91d22f4ea0f3b6c076ee8106bd157390977` | Supplemental allocations and size limits. Additional coverage target. |

The upstream fixture build used source-tree default configure, GCC 14.2.0-19 and Tcl 8.6.16
built from Debian's [source
archive](https://deb.debian.org/debian/pool/main/t/tcl8.6/tcl8.6_8.6.16+dfsg.orig.tar.gz)
SHA-256 `c3b6a803ea2e55cafa8b4b52546a6b3bb3722927dcf4bebe3a6549fd353702ea`. Configure
detected `localtime_r`, used the generated amalgamation and the standard test hooks. With
Tcl installed under a scratch prefix, run from an out-of-tree build directory. [Pinned
`test/tester.tcl`](https://sqlite.org/src/info/dfd8dd05b54bc493a8db6cc1263ee364c36e3c27fab258dad7305cd79b948f3f)

```sh
export PATH="$tcl_prefix/bin:$PATH"
export LD_LIBRARY_PATH="$tcl_prefix/lib"
"$sqlite_src/configure" --with-tcl="$tcl_prefix/lib"
make -j4 testfixture
for test in date date2 date3 date4 date5 timediff1 atof1 atof2; do
    TZ=UTC0 LC_ALL=C ./testfixture "$sqlite_src/test/$test.test"
done
```

## Coverage matrix

The merged evidence is the [native oracle][native], the [fixed core][core] and
its [laws][core-laws] and [regressions][core-tests], the [signed-leap bridge][leap],
and the [Windows DST profiles][windows]. The [fixed institution][institution]
projects SQL values and errors from its evaluator. `no_observation_iff` gives
unsupported outcomes no observation in the institution, while a SQL NULL is
an observed value. The institution's generic satisfaction law applies to the
supplied evaluator. The ordered adapter supplies the landed effectful evaluator
and keeps a completed run as its witness. [Ordered institution guide][ordered-guide]

The final published-head audit used [ordered SQL #5606]
`e9f30132969a1c701aaec9cc88d86941ef383c90` on main
`af591fe18585a8bcd174ee541873255825ee1ad1` after the weekday fix merged as
`cdf6a3c3641c0bbb42685057dbeb345761346d5a`. This checkout used the modifier
from main directly. `Effects.SQL.evalDateArgs` calls `Pure.applyModifier`.
The ordered PR adds the adapter and regressions and changes `Pure/Format.lean`
for omitted-time `strftime`. [Published replay][weekday-published-replay] · [Exact-head hosted CI][weekday-published-ci]

The pre-retarget replay used `e445e945baac84c4ab8159720382580ba25bf17d` on
integration base `dd084380fef71c0f7a0096be0093992dab7b8249`. The initial
post-retarget replay used pre-weekday `1992911a0d83e894c59d50ab60908a054ce23285`
after the [pure #5598] and [effects #5591] merges. The weekday diagnostic
used a local modifier overlay on `1992911a`, detailed below.
[Stack handoff][stack-handoff] · [Initial post-retarget CI][post-retarget-ci]

Lean `#guard`s execute the model. `Thms.lean` statements establish Lean
arithmetic, interface or interaction properties under their stated
hypotheses. The finite C comparisons check conformance for their supplied
inputs, build settings and provider replies.

| Source and interface | Lean definition and applicable laws | Native observations and Lean regressions | Open conformance coverage |
| --- | --- | --- | --- |
| `date.c:112–465,1184–1224`, inputs 1–12 and timezone suffix | [Core `parseFixedText`, `computeJD`, `computeYMD_HMS`, `finish`][core], [pure `materializeText` and `parseInitial`][input]. [Core laws][core-laws] prove the iJD bounds, millisecond split and reconstruction, exact fixed offsets and selected parse results. | [Baseline][native] covers spill, repeated T, offsets, time-only fallback, signed year, midnight roll, numeric text and BLOB. [Core tests][core-tests] cover fixed UTF-8 inputs and case-by-case cache and fraction boundaries. [Core C survey](sqlite-datetime-core.md#verification) reports bound TEXT and exhaustive calendar comparisons. The [pure differential suite][pure-c] binds UTF-16LE/BE, malformed encodings, I64 endpoints, NaN and infinities. | The pure bound-call entry checks full input byte lengths before scalar dispatch. The ordered effect stage starts with values already admitted by its caller. BOM processing, pointer-as-NULL handling and allocation failure are binding/materialization boundaries. |
| `date.c:419–425,692–722,852–868,885–901,1024–1166`, `util.c` numeric conversion and `printf.c` | [Pure `Number`][number] models decimal scanning and conversion, REAL-to-text and SQLite `%J`/fixed decimals. [Pure `applyModifier`][modifier] has exact binary32-derived limits, first-position reinterpretations, and staged binary64 multiply/add and truncation. | [Baseline][native] checks the JD top cut, early-1970 ambiguity, fractional Unix versus auto cutoff and half-ms rounding. The [pure differential suite][pure-c] adds `nextafter` neighbors, each signed unit limit, decimal-to-binary64 and REAL stringification sweeps. [Upstream tests](#upstream-tests) exercise `date3` and decimal conversion. | Full bit-for-bit conversion and modifier equivalence remain open. The arithmetic assumes the pinned floating-point build and connection digit setting. |
| `date.c:754–1174`, modifiers 1–29 and left-to-right state | [Pure `applyModifier`][modifier] handles units, three clock shifts, four calendar-shift forms, floor/ceiling debt, three start and three end forms, signed weekday, three numeric modes and both subsecond aliases. [SQL `evalDateArgs`][sql] delegates zone operations and finishes only after the chain. [Pure laws][pure-laws] cover the final grid, linear month shifts and iJD shift composition. | [Baseline][native] checks order, `SUBSECOND`, `1e-0`, `-0`, last month in year 9999 and output flag reset under `utc`. [Pure tests][pure-tests] and [differential suites][pure-c] exercise modifier placement, range limits and deterministic chains. [SQL tests][sql-tests] check early failure, ordered callbacks and provenance. | Published `e9f30132` matches the tested recovery, continuation and signed-renderer cases, including the lower-grid `weekday` matrix below. Full modifier equivalence remains open. |
| `date.c:1273–1405`, `date`, `time`, `datetime` | [Core `renderCivil` and `evalFixed`][core], [pure `output`][format], [ordered `eval` and `evalCurrentKeyword`][sql]. | [Baseline][native] and [core tests][core-tests] check UTF-8 TEXT and NULL, signed years, cache-dependent spill, offsets, `24:00`, and whole and fractional seconds. [SQL tests][sql-tests] exercise all three current keywords and omitted/explicit range handling. | The fixed evaluator covers these three for its single fixed input profile. All broader calls inherit pure and effect limits. Native coverage of all three bare keywords together and pathological VFS values belongs at the SQL boundary. |
| `date.c:1234–1266`, `julianday`, `unixepoch` | [Pure `julianDay`, `unixSeconds` and `unixSecondsSubsec`][number], [pure `output`][format]. The exact epoch and day split follow the [core laws][core-laws]. [Pure `unixSeconds_eq_floor`][pure-laws] requires nonnegative iJD. | [Baseline][native] checks JD REAL bits and `%J` reparse loss, plus pre-epoch INTEGER `-1`, REAL subsec bits and textual `%s`. [SQL tests][sql-tests] check the same REAL path with scripted now. | Binary64 operation/bit agreement over the full domain remains conditional. The signed-leap bridge proves elapsed differences for supported physical endpoints, with no physical-time meaning assigned to the raw SQL subtraction. |
| `date.c:1416–1649`, `strftime`, all 27 directives and literal bytes | [Pure `strftime` and its substitutions][format] and [numeric printers][number]. [SQL `evalRegistered`][sql] materializes the format, evaluates the date, then scans the directives. | [Baseline][native] has one all-directive row, `%Q`, dangling `%`, NULL/zero args, integer format, NUL BLOB, signed `%F` versus `date` and REAL/text `%J`. [Pure differential][pure-c] covers ISO Thursday edges, encoded formats and length-limit precedence in the pinned release profile. [SQL tests][sql-tests] observe a clock read before `%Q` rejection. | Edge `%G/%g/%V` in assertion-enabled builds and other allocator/text settings remain profile limits. The release profile covers positive out-of-range omitted reads. In an asserting build, reached `%j/%U/%W` can abort after the reset. |
| `date.c:1695–1784,1891`, `timediff(A,B)` | [Pure `difference`, `formatDifference` and `outputDifference`][difference]; [ordered `evalRegistered`][sql] finishes A before B, sharing the clock cache. [`Difference.replay_residual`][pure-laws] proves exact replay after the calendar anchor is chosen. | [Baseline][native] checks signed displacements, zero, NULL, wrong arity, full forward span and its replay; [upstream `timediff1`](#upstream-tests) tests both directions. [Pure differential][pure-c] checks reapplication to the iJD grid, including a two-retreat case. [SQL tests][sql-tests] check early NULL, arity and shared `now`. | The consolidated SQL stack uses the three-comparison pure alignment. Choosing the correct anchor and replaying the rendered text remain conformance tests. Unix timestamps cannot be reinterpreted here. |
| `date.c:444–465,1184–1224,1880–1900`, `os.c` VFS and VDBE cache/purity | [Effects `readClock`, `setCurrent`, `Purity.check`][effects], [effect laws][effects-laws], [ordered `eval`][sql]. `Interaction.run_iff`, `total`, and `functional` apply to the Lean interaction under the stated reply hypotheses. | [Baseline][native] checks shared reads, row-dependent steps, reset, CHECK failure, clock failure and zero retry. [Effects C][effects-c] adds v2 missing method, legacy truncation/retry and negative cache retention. [Effects tests][effects-tests] and [SQL tests][sql-tests] cover STAT4 fresh reads, rejection and keyword cache sharing. | Bytecode scheduling, planner hoisting and the no-datetime-build current keywords are adapter boundaries. Actual generated-column and expression-index behavior has upstream tests. SQL admission coalesces wrong arity and argument-limit errors into one constructor. |
| `date.c:548–681,870–883,903–933`, `localtime` and inverse `utc` | [Effects `LocaltimeBuild.select`, `localtimeInput`, `restoreLocaltime`, `utcSearch`, `zoneStep`][effects] and [laws][effects-laws]. Direct `time_t` bound, signed mapped-year range, probe corrections, early failure and caps are proved for the model. [Windows direct bridge][windows-bridge] equates the guard and whole-second query. | [Baseline][native] logs the exact threshold, gap/fold and failure seconds. [Effects C][effects-c], [Lean effects tests][effects-tests] and [ordered tests][sql-tests] cover mapped years, four probes, repeated-query failure, stage order and build selection. | C correspondence assumes normalized host `tm`, signed `time_t` of at least 32 bits, defined integer/cast operations and binary64 evaluation without contraction. The static-buffer, reentrant and omitted builds have native evidence. Secure CRT, `SQLITE_UNTESTABLE`, STAT4 and mutex placement are source/model evidence. |
| Documented leap seconds and historical time zones | [Nominal leap `elapsed_discrepancy` and bound][leap-laws] require supported endpoints on a sharp signed schedule. [Windows `vista2007_agrees_since_1987`][windows-laws] assumes the stated Eastern profiles and `Direct`. | [Leap examples][leap-tests] include insertion, deletion and cancellation. [Windows examples][windows-tests] exercise exact transition windows and the earlier counterexamples under the supplied rules. | The C probe's scripted calendar replies supply no native historical Windows result. Vista endpoint-row selection and actual CRT behavior are provider assumptions. Mapped-year dates can use a different seasonal rule. Future leap announcements need a new schedule pin. |
| Ordered institution projection of the seven scalar names | [Ordered `Context.Runs` and `model`][ordered-defs]; [`eval_iff`, `eval_value_iff`, `eval_error_iff`, `no_observation_iff`, `reduct_model` and `holds_translate_iff`][ordered-laws]. | [Lean adapter checks][ordered-checks] exercise ordinary typed outputs for all seven names, SQL NULL and arity errors, a stateful clock-to-localtime trace, below-grid start of month, omitted-time `strftime`, a completed unsupported result and an unanswered clock. | The projection quantifies over completed Lean runs under the supplied host relation. It inherits the ordered evaluator's C profile and excludes VM scheduling, pre-dispatch binding failures, bare current-time keywords and alternate datetime registration. [Ordered guide][ordered-guide] |

### Calendar-reset replay

The independent replay used pinned C 3.54.1 and the ordered Lean evaluator
with UTC civil replies (`gmtime_r` in C). The two grid-reset inputs were
`0,'-1 day'` and `'9999-12-31 23:59:59.999','+0.001 seconds'`. Each table
row appends the listed modifier, then `localtime, subsec` to `datetime`.
The paired control drops `localtime, subsec` and returns SQL NULL with an
empty callback trace. The original audit's end-of-day, weekday and fixed-unit
mismatches are resolved on this stack. [C modifiers][c-reset] · [Native tests][effects-c] · [Lean tests][sql-tests]

| Input and modifier | Unix second requested in both | SQL TEXT in both |
| --- | --- | --- |
| Either grid reset, `start of day/month/year` | `946684800` | `2000-01-01 00:00:00.000` |
| Either grid reset, `end of day/year` | `946771199` | `2000-01-01 23:59:59.999` |
| Either grid reset, `end of month` | `946684799` | `1999-12-31 23:59:59.999` |
| Below-grid reset, `weekday +1` | `946857600` | `2000-01-03 00:00:00.000` |
| `'2000-01-01','+10000 years'`, `+1 day` | `946771200` | `2000-01-02 00:00:00.000` |
| `'9999-12-31'`, `end of month` | `946684800` | `2000-01-01 00:00:00.000` |

The last row resets while computing January 10000. The invalid-year shift
followed immediately by `start of day` has no valid cache at the boundary
modifier's entry and returns NULL without reaching `localtime`. The
`timediff('2023-03-01','2023-01-31')` two-retreat case returns
`+0000-00-29 00:00:00.000` in both executions with an empty effect trace.
February 31 still overshoots March 1 after the first retreat. [Pure alignment][difference] · [Handoff][stack-handoff]

On the checked ordered head `5e0e9548`, structured shifts expose a
cache recovery difference. For example, use a UTC
callback with `datetime('2000-01-01','+10000 years','+01:00','localtime','subsec')`
or replace `+01:00` with `+0001-00-00`. Both have SQL NULL and no callback
without `localtime, subsec`.

| Structured shift after the invalid-year reset | C callback and SQL TEXT | Lean callback and SQL TEXT |
| --- | --- | --- |
| `+01:00` | `946688400`, `2000-01-01 01:00:00.000` | `946684800`, `2000-01-01 00:00:00.000` |
| `+0001-00-00` | `978307200`, `2001-01-01 00:00:00.000` | `946684800`, `2000-01-01 00:00:00.000` |

The C structured branches still compute with the reset object and apply the
shift before `localtime` clears the error. The shared Lean clock/calendar-shift
branches use the fixed core's sticky cache operations. These are defined
pinned-source observations with ordinary provider replies. [C structured modifiers][c-structured] · [Pure review][structured-review-pure] · [SQL review][structured-review-sql]

### Structured-shift sweep

Pure [c38909c4][structured-pure] moves signed clock and calendar shifts and
floor/ceiling onto its shared cache helpers. Independent staged Lean checks
on that exact Pure head confirm the retained error flag and intermediate iJD
for both signs, calendar shifts with a clock tail, end-of-day HMS and raw
numeric rejection. The pinned Pure suite matched 4,924 observations,
including 385 `timediff` reapplications. Pure
[692997c5][signed-pure] then updated `time` and `datetime` to use C's signed
digit arithmetic. Independent staged and direct output guards and the full
Pure suite passed on that exact head. [Pure cache recovery receipt][structured-pure-receipt] · [Pure renderer receipt][signed-pure-receipt]

The independent ordered sweep has 1,325 bound calls. It covers normal and
explicit-UTC controls, both grid edges, year and raw resets, retained reset
HMS, four- and five-digit year shifts, optional clock signs, timezone suffixes,
invalid fields, and NULL. It compares typed results and the **ordered** Unix
seconds for `localtime`, `utc`, repeated localtime, zone-to-zone sequences,
continuing modifiers and failures on the first or second callback.

| Ordered observation | Cases with a difference | Status |
| --- | --- | --- |
| Exact published `5e0e9548` with the older Pure modifier | 268 of 1,325 | Pre-retarget replay |
| Scratch application of the `c38909c4` modifier to `5e0e9548` | 2 of 1,325 | Diagnostic only. All callback traces agree. |
| Exact published `b905f1a5` with `c38909c4` | 2 of 1,325 | Pre-retarget replay. All callback traces agree. |
| Exact published `e445e945` with `692997c5` | 0 of 1,325 | Pre-retarget replay. All callback traces and results agree. |
| Exact published `1992911a` after both parent merges | 0 of 1,325 | Post-retarget replay. All callback traces and results agree. |

The two rows left on `b905f1a5` used
`datetime(0,'-1 day','+00:00:00.001','localtime','subsec')`
and `+01:02:03.004` in place of the clock shift. The source asks for
`946684800` and carries a negative `iJD % 1000` into `x.s`. Its subsec
renderer casts to int and derives bytes using signed C remainders. On
`e445e945`, C and Lean both return `0000-01-01 00:00:00.''(` and
`0000-01-01 00:00:00.''+`, respectively. The no-effect controls return SQL
NULL with no callback.

A separate 2,048-call renderer sweep exercised all 1,000 added fractional
milliseconds in `time` and `datetime`. On `b905f1a5` the two functions
produced different TEXT at residues 1–998, with matching traces. On exact
`e445e945`, all 2,048 results and traces agree, including the round-to-zero,
whole-second, NULL, callback failure and separate `strftime` controls.
The post-retarget replay of `1992911a` also matched all 2,048 outputs and
traces. The reported cache and signed-digit gaps are covered on both
published heads. [C localtime][c-localtime] · [C renderer][c-signed-ms] · [Ordered renderer handoff][signed-sql-handoff] · [Independent exact-head replay][signed-sql-receipt]

### Lower-grid weekday replay

The post-retarget recovery and renderer sweeps pass on `1992911a`. A separate
8,664-call weekday sweep found 630 differences on that same published head.
The sweep checks both directions, lower grid endpoints, invalid and NULL
modifiers, no-effect controls, `localtime`, UTC continuations, and recovery
with `+400 days` before a zone call. All differences occur in the early civil
tail. This is defined pinned-source behavior outside the documentation's
ordinary calendar range. [Pinned weekday branch][c-weekday] · [Independent weekday receipt][weekday-audit-receipt]

For `datetime('-4713-11-20', …)` with an identity UTC provider, the positive
no-effect `weekday 6` gives C TEXT `-4713-11-29 00:00:00` and Lean SQL NULL.
Both implementations give NULL for `weekday -6` alone. The following
continuations make their intermediate iJD difference observable.

| Modifier chain | Pinned C callback seconds and TEXT | Lean on `1992911a` callback seconds and TEXT |
| --- | --- | --- |
| `weekday 6, localtime, subsec` | `943833600`, `-4713-11-29 00:00:00.000` | `946684800`, `0000-01-01 00:00:00.000` |
| `weekday 6, localtime, +1 second, utc, subsec` | `943833600, 943833601`, `-4713-11-29 00:00:01.000` | `946684800, 946684801`, `0000-01-01 00:00:01.000` |
| `weekday -6, +400 days, localtime, subsec` | `977788800`, `-4712-12-26 00:00:00.000` | `977184000`, `-4712-12-19 00:00:00.000` |

The C weekday calculation preserves a negative remainder below the grid. It
adjusts by seven only when the remainder exceeds the target, then applies
the minus-direction correction separately. Reducing the difference modulo
seven can change the shift by a week before later modifiers run.

Pure [#5698][weekday-fix] at `941a65d8f9791c2b7c9fc500dfd280977f91281b`
passed warning-strict Pure and fixed-core builds and all 4,984 pinned Pure
observations. Its [hosted CI][weekday-ci] passed the Lean prove, aggregate
and time-budget jobs. The prove job used merge ref
`83ed7142604415f5dbc8c6ad80ba9a3d995eb4e2` with main parent
`25aa74406a926b3b700b45660e086b07dff24fef`. The budget counted 492 of 600
seconds.

The replay reproduced the owner's 26 original differences, including 16
callback trace differences. The baseline used pre-fix main
`a11b68652a4cb839663e7eb75498bcd97d4e95e8` for the 10 Pure rows and exact
post-retarget `1992911a` for the 16 callback-path rows. The fixed replay
matched each of the 20,032 structured, 18,424 weekday and 26 named controls.
It used exact #5698 for the 14,237 no-zone rows. The 24,245 callback-path rows
used a local overlay replacing only the modifier in post-retarget `1992911a`
with the exact #5698 blob. All 26 original differences corrected. The replay
verified the input identities and the archive hash
`48a14decf22fd34f76ba79e912339d507d6a587acfc72009e5c3db66b1e3b20e`.
[Owner matrix handoff][weekday-owner-matrix] · [Independent exact-matrix receipt][weekday-widened-receipt]

A separate independent matrix matched 14,160 no-zone calls on exact #5698
and 28,320 callback-path calls on the local post-retarget overlay. The tests
observed ordinary and lower-grid values, NULL, callback ordering and exact
seconds, recovery and first- or second-callback failures.

On the final published post-retarget head `e9f30132`, the owner matrices matched
all 38,482 results and traces without an overlay, including the 26 original
baseline differences. The independently generated 42,480 rows matched as
well. The published head inherits the exact audited modifier blob from main,
and its ordered regressions check the five named weekday rows.
[Published head handoff][weekday-published-handoff] · [Published no-overlay replay][weekday-published-replay]

This evidence tests the pinned Linux binary64 profile with supplied host
calendar replies. The Linux fixture uses scripted identity or fixed-offset
calendar replies and controlled failures. General C refinement, arbitrary
providers, native Windows CRT behavior and resource failures remain outside
the checked cases. [Earlier weekday hold and handoff][weekday-hold]

### Positive omitted-time `strftime`

On the pinned non-asserting release profile, a positive synthetic VFS iJD
above `464269060799999` can reach `strftime(format)` through the omitted
argument path. C resets the invalid YMD and recomputes iJD/HMS from the default
date. All 27 directive spellings matched Lean at `464269060800000` and
`9223372036854775807`. For example, `%F %T %J %s %G-%V` yields
`0000-00-00 00:00:00 2451544.5 946684800 1999-52`. In the same step the
explicit `strftime(format,'now')` reuses the sample and returns SQL NULL.
The last valid iJD produces `9999-12-31 23:59:59 59.999` for `%F %T %f`.
A NULL format produces no clock request. [SQL profile][sql-notes] · [Native tests][effects-c] · [Lean tests][sql-tests]

For an asserting `SQLITE_DEBUG` build, `%j`, `%U` and `%W` can trigger the
`daysAfterJan01` assertion on that reset state. The reached format prefix
matters. An unknown directive before `%j` returns NULL, while `%j` before
that unknown directive reaches the assertion. This scope applies to the
formatter reset path. A bare `time()` uses HMS first and still requires
`jd ≤ INT64_MAX - 43200000` for defined C arithmetic. [Pinned formatter][c-formatter] · [SQL profile][sql-notes]

### Profile limits and integration status

- Bad syntax, a misplaced `julianday`, a bad substitution and invalid final iJD
  ordinarily return SQL NULL. An installed failing local-time call returns step
  error 1. A missing effect reply leaves the interaction incomplete. `Pure.eval`
  alone reports reached time and timezone effects as unsupported. A nonfinite
  fraction that reaches a C floating-to-integer cast and repeated shifts that
  overflow C signed int64 are outside the defined C profile. The pure
  model reports these operations as unsupported when reached by its guarded
  stages. [Result types][core] · [Pure dispatcher][pure] · [Interaction laws][interaction-laws]
- The documentation promises a nominal Gregorian interval from year 0000 to
  year 9999 and requires the correct UTC or local input for zone modifiers. The
  negative-year tail, edge `%G/%g/%V`, cache replay after an intermediate
  range reset and fold/gap resolution are release observations. An accepted
  SQLite TEXT shape, `sqlite3_value_text` conversion and SQL lexer or binder
  semantics belong to different interfaces. [Documentation archive](https://sqlite.org/2026/sqlite-doc-3540100.zip) · [C range and inverse][c-range]
- Resource failure, text conversion failure, omitted-datetime builds, host
  wall-clock accuracy and time-zone data, CRT ABI/pointer details and exact
  prepare/VDBE behavior lie outside the assembled scalar model. `strftime`
  length handling assumes the pinned size-tracking allocator. The effect law
  for two-probe convergence requires the same nonzero additive offset at both
  queried instants. The Windows and leap results remain conditional on their
  supplied data and endpoint hypotheses. [Pure profile][pure-notes] · [Effects profile][effects-notes] · [SQL profile][sql-notes]

The pre-retarget [CI run][pre-retarget-ci] passed for ordered head
`e445e945baac84c4ab8159720382580ba25bf17d`. Main includes #5617's regenerated
Compact Layout Core quote and preview manifest. This repair concerns the
Compiler Explorer LP64 runtime. [Main repair #5617][main-repair] · [Stack handoff][stack-handoff]

On post-retarget head `1992911a0d83e894c59d50ab60908a054ce23285`, the two
independent sweeps matched all 3,373 typed results and ordered callback
traces. The pinned native transcript, all three native effects profiles,
warning-strict Lean datetime targets, staged Pure guards, and the Pure
suite's 4,924 observations (385 `timediff` reapplications) passed. Scoped
`make check` passed for the datetime targets.
The [post-retarget CI run][post-retarget-ci] passed for this published head.
The prove job checked GitHub's merge ref
`664bd5b6dd4f157ef8af05befc25eb86d7cdf3ef` against main
`2ce42faceae55b099e421d0b5cd88b552e7e7857`. The aggregate correctness and
time-budget checks passed.

On published post-retarget head `e9f30132`, warning-strict Lean builds, all
three pinned native effects profiles, the native baseline, scoped `make check`
and 4,984 Pure differential observations passed, including 385 `timediff`
reapplications. The earlier 1,325 recovery and 2,048 signed-renderer cases
also matched again on this head.
[Hosted CI][weekday-published-ci] passed Lean, aggregate and time budget on
this head. The prove job checked merge ref
`9f6550d5b1cd3c6ad1f78d3493c79ba80c953c2b` against main
`0981d8c109355d23c48b3457cc7396d5a5dd0e15`. The budget counted 371.5 of
600 seconds.

Integration clearance applied to exact #5606 `e9f30132969a1c701aaec9cc88d86941ef383c90`
only. That head was queued and merged as `56a1f0bb1e33e3ad02d70a4bdba0a23670ba7e19`.
The audited datetime sources and fixtures at the merge commit match the
published head. [Ordered merge][ordered-merge]

### Landed ordered institution

[#5620][ordered-institution] landed as
`027a5560706ab8392260223ed6b799299fb95f3c` from reviewed head
`101e69cf23597962021419eff300d0ae1c406c4e`. The adapter modules, proofs and
[guide][ordered-guide] match that head at the merge commit. Its hosted
Lean, aggregate and budget jobs passed. The prove job checked
`a6d3ae52b3d94bdd67715f3691ad61e4e5150221` against main
`ef65af3bb76bf7b3d4e78b4f6d3decbf7e525a1b` and selected
`Silmaril.Project.Formats.SqliteDateTime.Ordered.Checks`. The budget job counted
121.2 of 300 seconds. [Institution merge][ordered-institution-merge] · [Institution hosted CI][ordered-institution-ci]

`eval_iff` needs a witness from `Interaction.Runs` with the supplied stateful
host relation. The witness includes the ordered requests and replies, raw
result, outgoing clock cache and final host state. `eval_value_iff` includes
SQL NULL. `eval_error_iff` covers SQL errors. A completed unsupported run
contributes no SQL observation, and an unanswered request leaves its path
incomplete. Other allowed paths can still complete. `reduct_model` and
`holds_translate_iff` apply to all inclusions of subsets of the seven scalar
names, with observations, conjunction and negation in the sentence language.
These theorems describe the Lean observation model under the supplied host
interpretation. [Ordered laws][ordered-laws] · [Run semantics][effects-notes]

The adapter tests a below-grid `start of month` call with and without a
scripted UTC localtime reply at Unix second `946684800`. The check compares
the typed result, trace, host state and cache. The underlying source regressions cover
all three start modifiers at both iJD bounds. The adapter also tests selected
outputs for all seven scalars and the clock, NULL, error and incomplete-path
cases in the matrix. Its inherited differential evidence is finite and uses
defined C arithmetic, the pinned allocator profile and supplied providers.
General C refinement, arbitrary VFS or CRT behavior, native Windows CRT,
engine resource failures and physical elapsed time without an explicit leap
history remain outside this evidence. [Adapter checks][ordered-checks] · [Ordered source profile][sql-notes] · [Signed-leap assumptions][leap]

## Release differential

The same [SQL probe][version-probe] was run on official SQLite 3.46.0 and the
3.54.1 corpus amalgamation using GCC 14.2.0-19, glibc 2.41 and the reference
C flags above. Both builds ran in `LC_ALL=C`, `TZ=UTC0`, with a fresh in-memory
database. The probe uses fixed inputs. The 3.46.0 source ID is
`2024-05-23 13:25:27 96c92aba00c8375bc32fafcdf12429c58bd8aabfcadab6683e35bbb9cdebf19e`.
The official [3.46.0 ZIP][zip346] has SHA3-256
`1221eed70de626871912bfca144c00411f0c30d3c2b7935cff3963b63370ef7c`.

| Case | 3.46.0 | 3.54.1 |
| --- | --- | --- |
| Exact `2024-12-31 24:00` | `2025-01-01 24:00:00` | `2025-01-01 00:00:00` |
| Time-only `24:01` | `2000-01-02 24:01:00` | NULL |
| February 2024 `end of month`, `subsec` | NULL | `2024-02-29 23:59:59.999` |
| `weekday -1` and `weekday -0` on Saturday 2026-07-04 | NULL; `2026-07-05` | `2026-06-29`; `2026-06-28` |
| Control `%G/%g/%V`, positive Unix subsec and leap-year floor | `2020/20/53`; REAL `0.125`; `2025-02-28` | Same outputs |

The controls date the tested ISO week codes, floor and subsec to at least 3.46.0.
The direction distinction comes from the 3.54.0 weekday change, including the
observable behavior of signed zero. The hour-24 controls exercise the 3.54.1
fix. [3.46.0 release](https://sqlite.org/releaselog/3_46_0.html) ·
[3.54.0 release](https://sqlite.org/releaselog/3_54_0.html) · [Hour-24 check-in](https://sqlite.org/src/info/69071e25ca)

From the repository root, build each shell against its own amalgamation.

```sh
(
    set -eu
    scratch=$(mktemp -d)
    trap 'rm -rf "$scratch"' EXIT
    curl --fail --silent --show-error https://sqlite.org/2024/sqlite-amalgamation-3460000.zip -o "$scratch/346.zip"
    archive_hash=$(openssl dgst -sha3-256 "$scratch/346.zip")
    test "${archive_hash##* }" = 1221eed70de626871912bfca144c00411f0c30d3c2b7935cff3963b63370ef7c
    unzip -q "$scratch/346.zip" -d "$scratch"
    for source in "$scratch/sqlite-amalgamation-3460000" corpus/sqlite/upstream/sqlite-amalgamation-3540100; do
        gcc -std=gnu11 -O2 -ffp-contract=off -fno-fast-math \
            -DHAVE_LOCALTIME_R=1 -DSQLITE_THREADSAFE=1 -DSQLITE_OMIT_LOAD_EXTENSION=1 \
            "$source/shell.c" "$source/sqlite3.c" -lm -pthread -o "$scratch/sqlite3"
        LC_ALL=C TZ=UTC0 "$scratch/sqlite3" -batch -init /dev/null :memory: < tests/formats/sqlite-datetime/version-probe.sql
    done
)
```

[native]: ../../../tests/formats/sqlite-datetime/expected.txt
[version-probe]: ../../../tests/formats/sqlite-datetime/version-probe.sql
[core]: ../../../Silmaril/Formats/Sqlite/DateTime/Defs.lean
[core-laws]: ../../../Silmaril/Formats/Sqlite/DateTime/Thms.lean
[core-tests]: ../../../Silmaril/Formats/Sqlite/DateTime/Tests.lean
[institution]: ../../../Silmaril/Project/Formats/SqliteDateTime/Thms.lean
[leap]: sqlite-datetime-nominal-leap.md
[leap-laws]: ../../../Silmaril/Formats/Sqlite/DateTime/NominalLeap/Thms.lean
[leap-tests]: ../../../Silmaril/Formats/Sqlite/DateTime/NominalLeap/Tests.lean
[windows]: sqlite-windows-dst.md
[windows-laws]: ../../../Silmaril/Formats/Sqlite/DateTime/WindowsDST/Thms.lean
[windows-tests]: ../../../Silmaril/Formats/Sqlite/DateTime/WindowsDST/Tests.lean
[pure #5598]: https://github.com/hiloopai/silmaril-lean/pull/5598
[effects #5591]: https://github.com/hiloopai/silmaril-lean/pull/5591
[ordered SQL #5606]: https://github.com/hiloopai/silmaril-lean/pull/5606
[pure]: https://github.com/hiloopai/silmaril-lean/blob/f11122f3446856e14304456d7d329ed286cb5b92/Silmaril/Formats/Sqlite/DateTime/Pure/Defs.lean
[input]: https://github.com/hiloopai/silmaril-lean/blob/f11122f3446856e14304456d7d329ed286cb5b92/Silmaril/Formats/Sqlite/DateTime/Pure/Input.lean
[number]: https://github.com/hiloopai/silmaril-lean/blob/f11122f3446856e14304456d7d329ed286cb5b92/Silmaril/Formats/Sqlite/DateTime/Pure/Number.lean
[modifier]: https://github.com/hiloopai/silmaril-lean/blob/cdf6a3c3641c0bbb42685057dbeb345761346d5a/Silmaril/Formats/Sqlite/DateTime/Pure/Modifier.lean
[format]: https://github.com/hiloopai/silmaril-lean/blob/e9f30132969a1c701aaec9cc88d86941ef383c90/Silmaril/Formats/Sqlite/DateTime/Pure/Format.lean
[difference]: https://github.com/hiloopai/silmaril-lean/blob/f11122f3446856e14304456d7d329ed286cb5b92/Silmaril/Formats/Sqlite/DateTime/Pure/Difference.lean
[pure-notes]: https://github.com/hiloopai/silmaril-lean/blob/cdf6a3c3641c0bbb42685057dbeb345761346d5a/docs/projects/sqlite-datetime-pure.md
[pure-laws]: https://github.com/hiloopai/silmaril-lean/blob/f11122f3446856e14304456d7d329ed286cb5b92/Silmaril/Formats/Sqlite/DateTime/Pure/Thms.lean
[pure-tests]: https://github.com/hiloopai/silmaril-lean/blob/cdf6a3c3641c0bbb42685057dbeb345761346d5a/Silmaril/Formats/Sqlite/DateTime/Pure/Tests.lean
[pure-c]: https://github.com/hiloopai/silmaril-lean/blob/cdf6a3c3641c0bbb42685057dbeb345761346d5a/tests/formats/sqlite-datetime/pure/check.py
[effects]: https://github.com/hiloopai/silmaril-lean/blob/a7777f9915e026039931f96d4a34334f7386ab2e/Silmaril/Formats/Sqlite/DateTime/Effects/Defs.lean
[effects-tests]: https://github.com/hiloopai/silmaril-lean/blob/a7777f9915e026039931f96d4a34334f7386ab2e/Silmaril/Formats/Sqlite/DateTime/Effects/Tests.lean
[effects-laws]: https://github.com/hiloopai/silmaril-lean/blob/a7777f9915e026039931f96d4a34334f7386ab2e/Silmaril/Formats/Sqlite/DateTime/Effects/Thms.lean
[interaction-laws]: https://github.com/hiloopai/silmaril-lean/blob/a7777f9915e026039931f96d4a34334f7386ab2e/Silmaril/Formats/Sqlite/DateTime/Effects/Interaction/Thms.lean
[windows-bridge]: https://github.com/hiloopai/silmaril-lean/blob/a7777f9915e026039931f96d4a34334f7386ab2e/Silmaril/Formats/Sqlite/DateTime/Effects/WindowsDST/Thms.lean
[effects-notes]: https://github.com/hiloopai/silmaril-lean/blob/a7777f9915e026039931f96d4a34334f7386ab2e/docs/projects/sqlite-datetime-effects.md
[effects-c]: https://github.com/hiloopai/silmaril-lean/blob/e9f30132969a1c701aaec9cc88d86941ef383c90/tests/formats/sqlite-datetime-effects/native.c
[sql]: https://github.com/hiloopai/silmaril-lean/blob/e9f30132969a1c701aaec9cc88d86941ef383c90/Silmaril/Formats/Sqlite/DateTime/Effects/SQL/Defs.lean
[sql-tests]: https://github.com/hiloopai/silmaril-lean/blob/e9f30132969a1c701aaec9cc88d86941ef383c90/Silmaril/Formats/Sqlite/DateTime/Effects/SQL/Tests.lean
[sql-notes]: https://github.com/hiloopai/silmaril-lean/blob/e9f30132969a1c701aaec9cc88d86941ef383c90/docs/projects/sqlite-datetime-effects-sql.md
[c-reset]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L754-L1168
[c-range]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L467-L528
[stack-handoff]: https://github.com/hiloopai/silmaril-lean/pull/5606#issuecomment-7270823189
[structured-review-pure]: https://github.com/hiloopai/silmaril-lean/pull/5598#issuecomment-7270901787
[structured-review-sql]: https://github.com/hiloopai/silmaril-lean/pull/5606#issuecomment-7270902099
[c-structured]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L1048-L1116
[c-formatter]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L1416-L1649
[main-repair]: https://github.com/hiloopai/silmaril-lean/pull/5617
[zip346]: https://sqlite.org/2024/sqlite-amalgamation-3460000.zip
[structured-pure]: https://github.com/hiloopai/silmaril-lean/blob/c38909c4084bc75bc4b0a81b85e5e58a8635464f/Silmaril/Formats/Sqlite/DateTime/Pure/Modifier.lean
[structured-pure-receipt]: https://github.com/hiloopai/silmaril-lean/pull/5598#issuecomment-7271095072
[structured-sql-receipt]: https://github.com/hiloopai/silmaril-lean/pull/5606#issuecomment-7271161656
[c-signed-ms]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L1297-L1309
[c-localtime]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L646-L674
[signed-pure]: https://github.com/hiloopai/silmaril-lean/blob/f11122f3446856e14304456d7d329ed286cb5b92/Silmaril/Formats/Sqlite/DateTime/Pure/Format.lean
[signed-pure-receipt]: https://github.com/hiloopai/silmaril-lean/pull/5598#issuecomment-7271264651
[signed-sql-handoff]: https://github.com/hiloopai/silmaril-lean/pull/5606#issuecomment-7271280919
[signed-sql-receipt]: https://github.com/hiloopai/silmaril-lean/pull/5606#issuecomment-7271331775
[pre-retarget-ci]: https://github.com/hiloopai/silmaril-lean/actions/runs/46370612548
[post-retarget-ci]: https://github.com/hiloopai/silmaril-lean/actions/runs/46371631736
[c-weekday]: https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L942-L960
[weekday-fix]: https://github.com/hiloopai/silmaril-lean/pull/5698
[weekday-hold]: https://github.com/hiloopai/silmaril-lean/pull/5606#issuecomment-7271586462
[weekday-audit-receipt]: https://github.com/hiloopai/silmaril-lean/pull/5606#issuecomment-7271638688
[weekday-ci]: https://github.com/hiloopai/silmaril-lean/actions/runs/46372800529
[weekday-owner-matrix]: https://github.com/hiloopai/silmaril-lean/pull/5698#issuecomment-7271821017
[weekday-widened-receipt]: https://github.com/hiloopai/silmaril-lean/pull/5698#issuecomment-7271887747
[weekday-published-handoff]: https://github.com/hiloopai/silmaril-lean/pull/5606#issuecomment-7271973985
[weekday-published-ci]: https://github.com/hiloopai/silmaril-lean/actions/runs/46375315729
[weekday-published-replay]: https://github.com/hiloopai/silmaril-lean/pull/5606#issuecomment-7272034397
[ordered-merge]: https://github.com/hiloopai/silmaril-lean/commit/56a1f0bb1e33e3ad02d70a4bdba0a23670ba7e19
[ordered-institution]: https://github.com/hiloopai/silmaril-lean/pull/5620
[effects-runner]: https://github.com/hiloopai/silmaril-lean/blob/56a1f0bb1e33e3ad02d70a4bdba0a23670ba7e19/tests/formats/sqlite-datetime-effects/run.sh
[ordered-institution-merge]: https://github.com/hiloopai/silmaril-lean/commit/027a5560706ab8392260223ed6b799299fb95f3c
[ordered-institution-ci]: https://github.com/hiloopai/silmaril-lean/actions/runs/46376663576
[ordered-guide]: https://github.com/hiloopai/silmaril-lean/blob/027a5560706ab8392260223ed6b799299fb95f3c/docs/projects/sqlite-datetime-ordered-institution.md
[ordered-defs]: https://github.com/hiloopai/silmaril-lean/blob/027a5560706ab8392260223ed6b799299fb95f3c/Silmaril/Project/Formats/SqliteDateTime/Ordered/Defs.lean
[ordered-laws]: https://github.com/hiloopai/silmaril-lean/blob/027a5560706ab8392260223ed6b799299fb95f3c/Silmaril/Project/Formats/SqliteDateTime/Ordered/Thms.lean
[ordered-checks]: https://github.com/hiloopai/silmaril-lean/blob/027a5560706ab8392260223ed6b799299fb95f3c/Silmaril/Project/Formats/SqliteDateTime/Ordered/Checks.lean
