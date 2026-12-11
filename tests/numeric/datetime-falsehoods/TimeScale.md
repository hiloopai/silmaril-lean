# Time coordinates and physical scales

This leaf uses the row IDs from the [pinned inventory][inventory]. Its inputs
are frozen arithmetic fixtures. The Lean checks run without fetching data.

## Nominal Unix time, step UTC and duration units

- **M14 and M15.** POSIX.1-2024 §4.19, “Seconds Since the Epoch,” gives the
  UTC epoch 1970-01-01 00:00:00 and the nominal formula for nonnegative
  coordinates, with 86,400 seconds per day. POSIX leaves the calendar
  relationship undefined for a pre-1970 year or negative coordinate.
  The repository's signed model extends it by Euclidean division. Its
  landed tests check that −500 milliseconds denote −1/2 nominal second,
  and that this coordinate decodes to 1969-12-31 23:59:59.5. The
  conversion in the signed model is exact. The POSIX nominal definition
  holds on its stated domain. [POSIX][posix] · [Landed Unix clock tests][unix-tests]
- **M15, M32 and M74.** IERS Bulletin C 52, 2016-07-06, “UTC TIME STEP,”
  lists 23:59:59, 23:59:60 and 00:00:00 in succession and gives UTC − TAI
  as −36 s before the 2017-01-01 boundary and −37 s from that boundary.
  The C 72 `Leap_Second.dat` snapshot records the same change at MJD 57754
  (2017-01-01). For the two dates, Lean checks Gregorian day indices
  17166 and 17167. Multiply by 86400 and add the second of day for the
  nominal coordinate. For the TAI coordinate, additionally add 36 or
  37, respectively. TAI seconds are measured from 1970-01-01 00:00:00
  TAI. The historical encoder admits the half-open UTC interval
  [1972-01-01, 2027-06-28), corresponding to TAI seconds
  [63072010, 1814140837). Pre-1972 UTC at the nominal epoch falls outside
  that support. [Bulletin C 52][c52] · [Unix clock data and support][unix-guide]
- **M32.** The minute unit is 60 SI seconds. In the C 52 case, the clock
  minute begins at second 86340 of 2016-12-31 and ends at the 2017-01-01
  midnight, 61 SI seconds later. The landed tests check the 23:59:60.5
  label. ITU-R TF.460-6 specifies how a negative leap deletes the last
  second of a UTC month. In the synthetic schedule, place a deletion
  at day index 1 to isolate the same arithmetic. This shortens day 0's
  final minute to 59 SI seconds. The landed empty-fiber test checks the
  missing 23:59:59.5 label. [SI Brochure, Table 8][si] · [ITU-R TF.460-6, Annex 1 §2.1][tf460] · [Landed Unix clock tests][unix-tests]
- **M74.** The fixed hour unit is 60 × 60 SI seconds. Use UTC labels
  2016-12-31 23:00:00, 2017-01-01 00:00:00 and 01:00:00. The two
  differences on the nominal axis are both 3600 seconds. On the
  physical axis they are 3601 and 3600 SI seconds. M15 and M74 use the
  same duration-preservation property. M73 covers proper-time rates
  under a separate model. [SI Brochure, Table 8][si] · [Bulletin C 52][c52]

## Ordinary labels and measured rotation

**M34.** The fixed GMT+00 interpretation uses a zero zone offset on
ordinary nominal UTC labels. The mean-solar reading is represented here
by UT1. In Bulletin B 450, 2025-08-01, §1 “Final values,” use the
`UT1-UTC` column at 0 h UTC in the 2025-06-03 row (MJD 60829).
Divide +28.9611 ms by 1000 to obtain 289611/10000000 s. Subtract TAI −
UTC = 37 s to supply UT1 − TAI. The landed fixture computes the UT1
reading as 1748908800 + 289611/10000000 at TAI 1748908837. The local
law connects the comparison to that API. Zero DUT1 gives agreement and
the observed positive DUT1 gives distinct readings. The UTC fixture
supports one day [1748908837, 1748995237) in TAI seconds. The UT1 input
is a single sample at its exact epoch. The inventory leaves unqualified
“GMT” ambiguous. London civil time is the separate
M35 case in the inventory. [Bulletin B 450][b450] · [Time-scale source pins][scales-guide] · [Landed fixture][scale-tests]

## Epoch metadata and proper-time rates

- **M65, timebase.** Linux `time_namespaces(7)`, man-pages 6.19,
  “DESCRIPTION,” “/proc/pid/timens_offsets” and “NOTES,” documents
  namespace-relative offsets for `CLOCK_MONOTONIC`, including negative
  seconds subject to range checks and configuration before the first
  process enters. Checkpoint/restore is a stated motivation. The trace
  invents two samples relative to one reference clock: capture at
  reference 10 s with offset 0 s, restore at reference 15 s with offset
  −5 s. The returned clock reading is 10 s at both points. The epoch tag
  with its known offset recovers the reference instant. The trace is a
  permitted offset model, with no host run or incident asserted. The
  tag denotes a timebase and carries no inference about an inertial
  frame. [Linux man-pages 6.19][man-pages] · [Rendered manual][time-ns]
- **M65, M73 and M74, rates.** Each ideal proper clock is assigned one
  worldline and a positive constant rate, in proper seconds per
  coordinate second. Subtract readings to eliminate clock origins.
  Equal rates give equal elapsed durations on every shared positive
  coordinate interval. Rates 1 and 1 + ε with ε > 0 give strictly
  different durations on each such interval. For evidence that rates
  can differ, Chou et al., *Science* 329 (2010), pp. 1630–1633,
  Fig. 3B and its caption report a net relative frequency change of
  (4.1 ± 1.6) × 10⁻¹⁷ after elevating one Al⁺ optical clock 33 cm.
  The value is a dimensionless shift between comparison regimes,
  derived from the lower- and higher-height observations. Transcribe
  the central estimate 4.1 × 10⁻¹⁷ as 41/10¹⁸. The conditional Lean
  illustration assigns that input to ε and the reference rate to 1.
  The reported uncertainty remains measurement metadata. Elapsed SI
  seconds for a particular mountain, valley or deployment would require
  a physical model and observations for that scenario. [Published paper][chou]
- **M79.** The sequel predicts where unspecified software will run.
  A deployment test would require named software and a defined set of
  deployments. M73 gives the checked elapsed-time comparison. A flight
  artifact or strong-field physical calculation would need its own
  domain and evidence. [Archived sequel, item 79][sequel]

## Announced adjustments and a future cut

**M75.** The landed C 72 table records TAI − UTC in SI seconds at each
effective UTC date. Subtract consecutive offsets to obtain the signed
change in seconds. C 52 gives +1 at 2017-01-01. C 72 “INFORMATION ON
UTC − TAI,” dated 2026-07-06, announces no leap at the end of December
2026, so the 2027-01-01 decision is 0. The table expires at the start of
2027-06-28 UTC. Lean checks the documented query support and agreement
with any candidate preserving the table's prefix. At the first
June/December boundary beyond expiry (2027-07-01 00:00 UTC, day index
21000), add a +1 transition to one candidate and keep the other
candidate flat. Both preserve the same baseline and every adjustment
through the last supported day. They give different results at that cut.
These are hypothetical completions of the finite signed-schedule model.
The insertion is the first from expiry onward in its candidate. The
other candidate has no future transition. Future bulletin decisions
and physical or policy forecasts require evidence beyond this snapshot.
[Bulletin C 52][c52] · [Bulletin C 72][c72] · [Landed history tests][leap-tests] · [Leap history guide][leap-guide]

## Source pins and extraction

| Source | SHA-256 and extraction |
| --- | --- |
| [POSIX.1-2024][posix], Base Definitions, Issue 8, §4.19 | HTML `3cb91dff5e1f07b9a21e0ab7318560019b0401709c68cb8f6581e334f067dc6f`. Read the 86400 coefficient of `tm_yday` and the negative-coordinate qualification. |
| [BIPM SI Brochure][si], 9th edition, V4.01, June 2026, Table 8 | English PDF `5442eea2c680caf77a9d96879205a97f57c7c270b98a0bd0126c18fefe47e02c`. Read the minute and hour rows. |
| [IERS Bulletin C 52][c52], 2016-07-06 | Text `e798dcb63dce37d4411f58a7d47e62f5fc170724eb4fb0dd039324ca2894cab0`. Read “UTC TIME STEP.” |
| [IERS `Leap_Second.dat`][leap-file] through C 72 | Text `6cb6f5d4b819f2e568e25db4b0b26d89dedf031fdffb18bc94d40f4e94e268d7`. Check the header expiry, baseline 1 January 1972, and last two rows (MJD 57204 and 57754). Use these signed changes from the landed schedule. |
| [IERS Bulletin C 72][c72], 2026-07-06 | Text `310e172eadacacca3adf92cb9bd646fcc0d6320e35e996a106d2644ede3b52f0`. Read “INFORMATION ON UTC − TAI.” |
| [IERS Bulletin B 450][b450], 2025-08-01 | Text `8efa8a7c2a7b12e275716c3ecd15116ad582686f34529143e41191951f7ec7c2`. Search for `60829` within §1 and read the `UT1-UTC` column in ms. |
| [ITU-R TF.460-6][tf460], February 2002 | English PDF `cfe0ea6c3052ce6311085161a550d289937c8bd4bb258c6f402c371c1252e679`. Read Annex 1 §2.1 for the transition from 23:59:58 to 00:00:00 under a deletion. |
| [Linux man-pages 6.19][man-pages] | Tarball `fc0c620f07b4eba8ede128fbc267db5ebb4a67bab1aca3b01e5734956baf5572`. Extract `man-pages-6.19/man/man7/time_namespaces.7` with `tar -xOzf`. Member SHA-256 `2877af3ecdc14030a50c3a387b01a9f8c6d920620c51f96550b2796cdb86040e`. The arithmetic trace uses integer-second offsets and the sum of reference and offset. |
| [Chou et al.][chou], DOI [10.1126/science.1192720][chou-doi], 2010-09-24 | NIST PDF `e687c386989c820f171aca25fe0f55165c19506a144609efe83f4f16178d5d7b`. Read Fig. 3B and its caption, p. 1632, or use `pdftotext -layout` and search for “elevated by 33 cm.” |

## Run the checks

```sh
lake build --wfail DatetimeFalsehoodsTimeScaleTests
lake env lean -DautoImplicit=false -DwarningAsError=true tests/numeric/datetime-falsehoods/TimeScale.lean
```

[inventory]: https://github.com/hiloopai/silmaril-lean/blob/7fbac3b1245a730ce0d65114236b9fab8cf8e6d0/docs/projects/datetime-falsehoods.md
[sequel]: https://web.archive.org/web/20261116233739id_/https://infiniteundo.com/post/25509354022/more-falsehoods-programmers-believe-about-time
[posix]: https://pubs.opengroup.org/onlinepubs/9799919799/basedefs/V1_chap04.html#tag_04_19
[si]: https://www.bipm.org/documents/20126/41483022/SI-Brochure-9-EN.pdf/2d2b50bf-f2b4-9661-f402-5f9d66e4b507?version=7.0&t=1780410776583&download=true
[c52]: https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.52
[c72]: https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.72
[b450]: https://datacenter.iers.org/data/207/bulletinb.450
[tf460]: https://www.itu.int/dms_pubrec/itu-r/rec/tf/R-REC-TF.460-6-200202-I!!PDF-E.pdf
[leap-file]: https://hpiers.obspm.fr/iers/bul/bulc/Leap_Second.dat
[man-pages]: https://cdn.kernel.org/pub/linux/docs/man-pages/man-pages-6.19.tar.gz
[time-ns]: https://www.man7.org/linux/man-pages/man7/time_namespaces.7.html
[chou]: https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=905055
[chou-doi]: https://doi.org/10.1126/science.1192720
[leap-guide]: ../../../docs/projects/numerics/leap-adjustments.md
[unix-guide]: ../../../docs/projects/numerics/unix-clock.md#signed-leap-schedule-and-published-support
[scales-guide]: ../../../docs/projects/numerics/time-scales.md#source-pins-and-check
[unix-tests]: ../../../Silmaril/Numeric/UnixClock/Tests.lean
[scale-tests]: ../../../Silmaril/Numeric/TimeScale/Tests.lean
[leap-tests]: ../../../Silmaril/Numeric/LeapAdjustment/Tests.lean
