# Infinite Undo duration checks

The primary batch E rows are M12, M37, M38 and M47. All four have status P in
the pinned inventory. Batch E has no primary B or S rows. M15 and M23 are
cross-references for the leap and reset parts of M38. This leaf checks those
parts independently and imports no other falsehood batch.
[Inventory at 7fbac3b1245a730ce0d65114236b9fab8cf8e6d0](https://github.com/hiloopai/silmaril-lean/blob/7fbac3b1245a730ce0d65114236b9fab8cf8e6d0/docs/projects/datetime-falsehoods.md#sequel)

The original claims are numbered items 12, 37, 38 and 47 of the 2012-06-20
sequel. The inventory pins its 2026-11-16 23:37:39 UTC raw archive response
(gzip-compressed as served) to SHA-256
`c830ead5ee7b860b39a9357a88f02307d2264b3cad30ddfd2b02e4532ad05c11`.
All four items are also on p. 5 of Sussman v1.0.3.
[Archived sequel](https://web.archive.org/web/20261116233739id_/https://infiniteundo.com/post/25509354022/more-falsehoods-programmers-believe-about-time) ·
[Preprint v1.0.3](https://doi.org/10.5281/zenodo.17070518)

## M12 and M37. Civil days and fixed translations

The calendar shift preserves the starting wall time of day and advances the
proleptic Gregorian day index by a signed day count. It needs a supported
starting instant and exactly one supported candidate for the target. Its
inputs and outputs are unbounded signed nominal Unix nanoseconds since the
epoch label 1970-01-01 00:00:00 UTC. The local wall coordinate counts uniform
days from local 1970-01-01 00:00:00. A day is 86,400 nominal seconds on both
coordinates. The fixed-offset result covers every starting nanosecond, signed
day count and fixed offset. In that model the inverse candidate is unique
everywhere.

The New York fixture uses IANA tzdata 2025b archive SHA-256
`11810413345fc7805017e27ea9fa4885fd74cd61b2911711ad038f5d28d71474`.
The `northamerica` source has the two `Rule US 2007 max` rows for March and
November (lines 188–189) and `Zone America/New_York` (lines 341–346).
The vendored Lean zone regression uses the same bounded schedule. Its
fixture definitions are private and its checks do not apply a civil shift.
[Archive](https://data.iana.org/time-zones/releases/tzdata2025b.tar.gz) ·
[Source](https://github.com/eggert/tz/blob/2025b/northamerica#L188-L189) ·
[Zone regression](../../../Silmaril/Numeric/TimeZone/Tests.lean) ·
[Zone reproduction](../../../docs/projects/numerics/time-zone-rules.md#iana-examples)

From the extracted release, glibc `zic` 2.41 and `zdump` give the cuts with:

```sh
mkdir -p zoneinfo
zic -d "$PWD/zoneinfo" northamerica
TZDIR="$PWD/zoneinfo" zdump -V -c 2025,2026 America/New_York
date -u -d '2025-03-09 07:00:00' +%s
date -u -d '2025-11-02 06:00:00' +%s
```

The schedule starts at −18,000 seconds. The spring cut at 1741503600
changes it to −14,400 and the fall cut at 1762063200 restores −18,000.
Both are inclusive starts of the new offset. The support is the half-open
nominal interval `[1735689600, 1767225600)` seconds, the UTC calendar year
2025. The Lean fixture scales each integer second by 10⁹. The chosen local
appointments are authored queries against the release.

| Start and operation | Nominal UTC endpoints in seconds | Calculation |
| --- | --- | --- |
| M12 Mar 8 noon, +1 civil day | 1741453200 → 1741536000 | 17:00 UTC → 16:00 UTC the next day, producing Mar 9 noon |
| M12 Mar 8 noon, +24 hours | 1741453200 → 1741539600 | 17:00 UTC → 17:00 UTC the next day, producing Mar 9 13:00 |
| M12 Mar 8 02:30, +1 civil day | 1741419000 → no candidate | 07:30 UTC at the start. The Mar 9 target falls inside the skipped [02:00, 03:00) wall interval |
| M37 Mar 8 noon, +1 civil week | 1741453200 → 1742054400 | 17:00 UTC → Mar 15 16:00 UTC, a difference of 601,200 s |
| M37 Nov 1 noon, +1 civil week | 1762012800 → 1762621200 | 16:00 UTC → Nov 8 17:00 UTC, a difference of 608,400 s |
| M37 fixed +168 hours from those starts | 1741453200 → 1742058000 and 1762012800 → 1762617600 | Add 604,800 s to each start |

The physical coordinate is SI seconds from 1970-01-01 00:00:00 TAI. The
IERS clock below has a constant 37-second correction throughout the 2025
fixture. From physical `[1735689637, 1767225637)`, the nominal projection
subtracts 37. From nominal `[1735689600, 1767225600)`, the inverse adds 37
and is unique within the physical window. The checked equivalence of
differences applies in both directions to pairs with both endpoints in these
windows, on exact real seconds. The timezone handoff uses values on the
nominal nanosecond grid. The 167 and 169 nominal hours are therefore also
167 and 169 SI hours. A fixed 24-hour or 168-hour translation has exactly
86,400 or 604,800 nominal seconds and the same number of SI seconds whenever
both endpoints lie in the window. M12's word “easy” has no cost model. Its
checked reading distinguishes fixed translation from local calendar addition.
[Unix clock coordinates and composition](../../../docs/projects/numerics/unix-clock.md)

## M38 and M47. Endpoint differences

For two events on a shared domain of exact real-valued coordinates, the
difference of clock readings equals the reference elapsed difference if and
only if the additive reading error agrees at the endpoints. Both directions
use the same two events, so the signed identity holds in either order.
Elapsed time in the examples uses chronological order. An ideal unit-rate
affine clock satisfies the law for every pair of real instants. An
implementation with quantization or distinct epochs/rates needs its own
measurement contract.

The IERS leap fixture uses Bulletin C 52 (2016-07-06), UTC time step on
2017-01-01, SHA-256
`e798dcb63dce37d4411f58a7d47e62f5fc170724eb4fb0dd039324ca2894cab0`.
It documents the 23:59:59, 23:59:60, 00:00:00 sequence and TAI minus UTC
of +36 s before the cut and +37 s after it. The imported `iersSchedule`
uses `Leap_Second.dat` through Bulletin C 72, SHA-256
`6cb6f5d4b819f2e568e25db4b0b26d89dedf031fdffb18bc94d40f4e94e268d7`,
and historical support `[63072010, 1814140837)` SI seconds on the TAI
coordinate. The repo's UnixClock regression already validates the dated
rows and a fractional leap label. This leaf uses the same API and checks
the ordinary endpoints used by these claims.
[Bulletin C 52](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.52) ·
[Unix clock support and source digests](../../../docs/projects/numerics/unix-clock.md#signed-leap-schedule-and-published-support) ·
[Unix clock regression](../../../Silmaril/Numeric/UnixClock/Tests.lean)

For each ordinary label, compute nominal seconds as `86400 * epochDay +
secondOfDay`. Then add the tabulated TAI minus UTC for its physical
coordinate. The checked right-edge projection returns the ordinary nominal
reading at each supported endpoint.

| UTC label | Nominal seconds | Physical SI seconds |
| --- | ---: | ---: |
| 2016-12-31 23:59:00 | 1483228740 | 1483228776 |
| 2016-12-31 23:59:59 | 1483228799 | 1483228835 |
| 2017-01-01 00:00:00 | 1483228800 | 1483228837 |

M38's reset is a synthetic set operation. POSIX.1-2024 Issue 8
`clock_getres`, `clock_gettime`, `clock_settime`, DESCRIPTION and the
`CLOCK_REALTIME` paragraphs describe setting the real-time clock. Page
SHA-256 is `71b134895b554e33f242b05f3c2a12934109053bbe77af83e814892a5ac3638c`.
The exact-real model has unit rate on either side of the cut. Its authored
trace runs from reference 0 to 120 s, with a −30 s change at reference 60 s,
giving a reading difference of 90 s, a signed error of −30 s, and an absolute
error of 30 s.
[POSIX clock API](https://pubs.opengroup.org/onlinepubs/9799919799/functions/clock_getres.html)

## M47. Appendix E addition

The W3C XML Schema Part 2: Datatypes Second Edition of 2004-10-28,
`datatypes.html` SHA-256
`980de872aa2c50013d5202176eb85eef3f183a7df635fdcb6b4aa34c1c12eb72`,
defines the algorithm in E.1 and supplies the order-dependent dates in E.2.
This leaf models the `P1D` and `P1M` operations on valid proleptic Gregorian
date-only inputs. Advance a day by one on the signed epoch-day axis. For
`P1M`, move to the successor month and take the minimum of the original
day and the target month's length. The published case starts at 2000-03-30.
Day then month passes through March 31 and clips to April 30. Month then
day passes through April 30 and rolls to May 1. The simplified comparison
is an unbounded uniform calendar with 30 days per month, where +1 day and
+1 month are commuting translations on every signed epoch day. In either
model the commutation predicate requires both orders to yield a date.
[Appendix E.1](https://www.w3.org/TR/2004/REC-xmlschema-2-20041028/datatypes.html#d0e11648) ·
[Appendix E.2](https://www.w3.org/TR/2004/REC-xmlschema-2-20041028/datatypes.html#adding-durations-to-instants-commutativity-associativity)

E.1 treats input leap-second fields as overflows and then counts uniform
60-second minutes. From the ordinary 2016-12-31 23:59:00 label, the nominal
minute reaches midnight. Midnight is 61 SI seconds away on step UTC, and
a fixed 60 SI seconds reaches the 23:59:60 label. This checks the scope of
using the uniform-minute calculation as a physical rollover. M47's
“all cases” has no independent correctness criterion. The checks cover the
published date-only example and the stated minute boundary. They leave full
XSD conformance, parsing, partial fields, and mixed durations outside scope.
[Appendix E.1](https://www.w3.org/TR/2004/REC-xmlschema-2-20041028/datatypes.html#d0e11648) ·
[Bulletin C 52](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.52)
