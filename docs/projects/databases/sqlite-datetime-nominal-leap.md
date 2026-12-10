# SQLite 3.54.1 nominal elapsed time and leap seconds

The public Lean entry point is
[`Silmaril.Formats.Sqlite.DateTime.NominalLeap.Thms`](../../../Silmaril/Formats/Sqlite/DateTime/NominalLeap/Thms.lean).
It compares SQLite's exact nominal calendar with elapsed SI seconds on the TAI
axis for ordinary UTC labels. Both endpoints use the same signed history.

## SQLite source profile

SQLite 3.54.1 (2026-10-16) is pinned at Git
`57520227c95396ce39ba6ecaac8d475b78dd3964` and Fossil
`555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76`.
The pinned `src/date.c` has SHA-256
`7b37f51b1fa755be3e852e8fb17220916d4d45c77aa56c2736618da0a7f0f25f`.
The date-function documentation specifies the Gregorian calendar, 86,400
seconds per day and omission of leap seconds. In the pinned `src/date.c`,
`parseHhMmSs` uses the `e` bound of 59 for the seconds field. The parser
checks this before consuming a fractional part, so both `23:59:60` and
`23:59:60.500` fail. `computeJD` uses 86,400,000 milliseconds per day.
[Release](https://www.sqlite.org/releaselog/3_54_1.html) ·
[Fossil identity](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/manifest.uuid) ·
[Pinned parser](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L109-L244) ·
[Pinned Julian conversion](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L274-L299) ·
[Date-function documentation](https://www.sqlite.org/lang_datefunc.html#caveats_and_bugs)

A `Label` gives a normalized Gregorian epoch day and an exact second within
that day. `Label.Nominal` requires years 0000–9999 and a second in
`[0, 86400)`. The model begins after normalization of calendar fields and
offsets. The ordinary label for the next midnight represents a successfully
normalized `24:00` spelling. `Endpoint` additionally requires the label's
day to be covered by the specified history and its second to exist on that
UTC day. The inserted interval `[86400, 86401)` is outside the ordinary
domain. A negative leap deletes `[86399, 86400)` from physical UTC even though
it is present on SQLite's nominal day. At a positive leap's following
midnight, the model admits the ordinary midnight branch of the sharp
projection.

## Versioned UTC coverage

The historical checks use the existing
[`LeapAdjustment.iersC72`](../../../Silmaril/Numeric/LeapAdjustment/Defs.lean),
IERS `Leap_Second.dat` through Bulletin C 72 (2026-07-06), with SHA-256
`6cb6f5d4b819f2e568e25db4b0b26d89dedf031fdffb18bc94d40f4e94e268d7`.
It covers UTC days from 1972-01-01 inclusive to 2027-06-28 exclusive
(epoch days 730 and 20997). The corresponding TAI interval is
`[63072010, 1814140837)` seconds from 1970-01-01 00:00:00 TAI.
The initial 10 seconds form the baseline,
which cancels in elapsed differences. The table contains 27 insertions and
no deletions. The generic proofs also apply to synthetic negative
adjustments. [IERS table](https://hpiers.obspm.fr/iers/bul/bulc/Leap_Second.dat) ·
[Bulletin C 72](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.72)

SQLite's nominal calendar continues to apply before 1972. C 72 supplies no
physical comparison for that period or from expiry onward. Pre-1972 UTC
used fractional offsets and rate adjustments that require a different
historical model. [USNO TAI–UTC history](https://maia.usno.navy.mil/ser7/tai-utc.dat)

## Proved comparison

For endpoints in chronological order, the crossing set contains the
transition midnights **strictly after the start and at or before the end**.
If the earlier and later labels have Gregorian days `a` and `b`, these
are the listed transition days in `(a, b]`. The implementation proves the
same crossing condition on the physical TAI axis. The signed sum uses +1
for an insertion and −1 for a deletion. Reversing the endpoints negates
the sum, and any two endpoints on the same day have zero discrepancy.

```text
physical elapsed seconds − nominal elapsed seconds = signed crossing sum
|physical elapsed seconds − nominal elapsed seconds| ≤ crossed adjustment count
```

Each adjustment has mass one, so the count is also the sum of absolute
adjustments. For paired admitted UTC midnights with signed calendar-day
difference `n`, nominal elapsed time is `86400 * n` seconds and physical
elapsed time is `86400 * n + signed crossing sum` seconds. In uniform-day
units, the discrepancy is the signed sum divided by 86,400. Consecutive
midnights therefore span 86,399, 86,400 or 86,401 SI seconds, according to
the adjustment at the second midnight.

For future integration with SQLite's integer `iJD`, the exact coordinate
is `210866760000000 + 1000 * nominalUnixSeconds`. The offset is
`2440587.5 * 86400000`, with JD 2440587.5 at the Unix epoch. The offset
cancels in elapsed differences, and the discrepancy in exact milliseconds
is 1,000 times the signed crossing sum. C parsing and rounding, integer range and
modifier behavior, binary64 `julianday()` or `unixepoch('subsec')` error,
VFS clocks, time-zone conversion, UT1 and smeared clocks are outside the
comparison. The adjustment count supplies a bound only for the exact step
UTC versus nominal elapsed difference.
[Pinned Unix-epoch conversion](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L885-L905) ·
[Pinned SQL result conversion](https://github.com/sqlite/sqlite/blob/57520227c95396ce39ba6ecaac8d475b78dd3964/src/date.c#L1235-L1265)

## Verification

```sh
lake build --wfail +Silmaril.Formats.Sqlite.DateTime.NominalLeap.Tests
```

The Lean regressions check the December 2016 insertion, reverse
orientation, the midnight crossing boundaries, the C 72 coverage limits, a
synthetic deleted fractional label and a shortened UTC day, and cancellation
of opposite signed adjustments. [Regression module](../../../Silmaril/Formats/Sqlite/DateTime/NominalLeap/Tests.lean)

The following probe uses the pinned amalgamation already present in the
repository. The expected second row is `1|1|1|86400` after the version and
source ID.

```sh
sqlite_src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
cc -O2 -DSQLITE_THREADSAFE=0 -DSQLITE_OMIT_LOAD_EXTENSION \
  "$sqlite_src/shell.c" "$sqlite_src/sqlite3.c" -lm -o /tmp/sqlite-3541
/tmp/sqlite-3541 -batch -list :memory: <<'SQL'
SELECT sqlite_version(), sqlite_source_id();
SELECT datetime('2016-12-31 23:59:60Z') IS NULL,
       datetime('2016-12-31 23:59:60.500Z') IS NULL,
       unixepoch('2017-01-01 00:00:00Z') - unixepoch('2016-12-31 23:59:59Z'),
       unixepoch('2017-01-01') - unixepoch('2016-12-31');
SQL
```
