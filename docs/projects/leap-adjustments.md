# Versioned leap adjustments

`Silmaril.Numeric.LeapAdjustment` adds published validity windows to
[`UnixClock.Schedule`](unix-clock.md). A transition day is the Gregorian day
index from 1970-01-01 of the **first midnight after** an adjustment. The
baseline is TAI − UTC on the first covered day. A positive adjustment adds
one second to this offset and to the previous civil day's length. A negative
adjustment subtracts one. The history invariant places every transition
strictly inside the table's day interval, so the adjacent days are covered.

`History.adjustment?` returns a signed integer on a covered day, including
zero for a day with no change. It returns `none` outside the table. The
physical window is `[startTAI, endTAI)` in SI seconds from 1970-01-01
00:00:00 **TAI**. A Gregorian bound at day `d` is converted using
`Schedule.midnight d = 86400 * d + baseline + offset d` with the same
table. The exclusive endpoint uses the final listed offset to locate the
expiry boundary. It grants no support at that instant. The Lean law
`History.mem_domain_iff` identifies these physical bounds with the covered
civil days. `History.taiMinusUTC?`, `History.sharp` and `History.smear`
restrict their answers to the physical window. The historical model begins
in the UTC step era and leaves pre-1972 UTC outside its support.

## IERS revisions

Both tables establish TAI − UTC = 10 s on 1972-01-01 and give the same 27
positive changes. The last listed insertion is 2016-12-31, whose following
midnight (2017-01-01, day 17167) starts with TAI − UTC = 37 s.
`c71_sharp_agrees_c72` checks agreement on the earlier support. C 72's
physical domain is definitionally the historical domain already exposed
by UnixClock. Bulletin C 52 announced the 2016 insertion and gives the
23:59:59, 23:59:60 and 00:00:00 sequence.
[Bulletin C 52](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.52)

| Lean dataset | Publication and decision | Exclusive table expiry (UTC midnight) | Half-open TAI bounds (seconds) |
| --- | --- | --- | --- |
| `iersC71` | IERS Bulletin C 71, 2026-01-06, no leap at end-June 2026. The IERS table is preserved by IANA tzdata 2026a. | 2026-12-28 | `[63072010, 1798416037)` |
| `iersC72` | IERS Bulletin C 72, 2026-07-06, no leap at end-December 2026. This was the latest numbered bulletin returned by the IERS current-bulletin endpoint on 2026-11-30. | 2027-06-28 | `[63072010, 1814140837)` |

C 72 says “NO leap second will be introduced at the end of December 2026.”
It gives “from 2017 January 1, 0h UTC, until further notice : UTC-TAI = -37 s”.
The explicit no-leap decision is for end-December. The June 2027 expiry is
metadata in the separate table file. The observed last insertion is a
property of these fixed rows. The bulletin's “until further notice” leaves
future adjustments open.
[Bulletin C 72](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.72) ·
[IERS table](https://hpiers.obspm.fr/iers/bul/bulc/Leap_Second.dat)

The C 71 NTP table's `#$` timestamp is 2026-01-06 11:14:18 UTC and its
`#@` timestamp encodes the 2026-12-28 expiry. The archive member and
tagged Git revision supply identical bytes.
[Bulletin C 71](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.71) ·
[IANA tzdata 2026a archive](https://data.iana.org/time-zones/releases/tzdata2026a.tar.gz) ·
[Pinned leap-seconds.list](https://raw.githubusercontent.com/eggert/tz/dd6be6d1558163517ec55c652efac70842c3b4cc/leap-seconds.list)

| Source artifact | SHA-256 of fetched bytes |
| --- | --- |
| [IERS Bulletin C 52](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.52) | `e798dcb63dce37d4411f58a7d47e62f5fc170724eb4fb0dd039324ca2894cab0` |
| [IERS Bulletin C 71](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.71) | `270d0321a11e87e375edccbed9760eefe86a204c1e38ef2d0a50dfe1e7d20adc` |
| [IANA tzdata 2026a archive](https://data.iana.org/time-zones/releases/tzdata2026a.tar.gz) | `77b541725937bb53bd92bd484c0b43bec8545e2d3431ee01f04ef8f2203ba2b7` |
| [IERS NTP table in IANA 2026a](https://raw.githubusercontent.com/eggert/tz/dd6be6d1558163517ec55c652efac70842c3b4cc/leap-seconds.list) | `506e737d1a950148f0daed3c75a55ad497a0f2fa1a82661a361882dd8f4b2093` |
| [IERS Bulletin C 72](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.72), byte-identical to the [current endpoint](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.dat) at retrieval | `310e172eadacacca3adf92cb9bd646fcc0d6320e35e996a106d2644ede3b52f0` |
| [IERS Leap_Second.dat through C 72](https://hpiers.obspm.fr/iers/bul/bulc/Leap_Second.dat) | `6cb6f5d4b819f2e568e25db4b0b26d89dedf031fdffb18bc94d40f4e94e268d7` |

## CGPM resolutions and conditional models

The 26th CGPM's Resolution 2 (2018) defines TAI and describes UTC as
having the same rate and an integral-second offset. ITU-R TF.460-6
(2002), Annex 1 §§1.2 and 2, gives the step-era UTC–UT1 tolerance of
±0.9 s, both adjustment signs, month-end preferences and the IERS
announcement role. The 27th CGPM's Resolution 4 (2022) adopted the
decision to increase the maximum in or before 2035 and asked the CIPM
to propose a new maximum, implementation plan and review period.
[CGPM 2018 Resolution 2](https://www.bipm.org/en/committees/cg/cgpm/26-2018/resolution-2) ·
[ITU-R TF.460-6](https://www.itu.int/rec/R-REC-TF.460-6-200202-I/en) ·
[CGPM 2022 Resolution 4](https://www.bipm.org/en/cgpm-2022/resolution-4)

The 28th CGPM met on 13–15 October 2026. Its adopted Resolution 5,
*On the technical actions needed to ensure the continuity of UTC*,
“decides that” the following apply.

> continuous UTC will become effective on 20 May 2027,
>
> the maximum value for the difference |UT1-UTC| will be 3 600 seconds
> (1 hour), ensuring the long term continuity for UTC for several centuries,

The authoritative French text says “décide que”.

> l’UTC continu entrera en vigueur le 20 mai 2027,
>
> la valeur maximale pour la différence |UT1-UTC| sera de 3 600 secondes
> (1 heure), ce qui assurera une continuité à long terme de l’UTC pendant
> plusieurs siècles,

Both BIPM URLs returned HTTP 200 on 2026-11-30. The meeting page lists
Resolution 5 among its resolutions and the English page identifies the
French text as official. The DOI links resolved to the same language
pages. The SHA-256s below identify the fetched HTML responses, whose
site markup can vary between requests.
[28th CGPM meeting and resolutions](https://www.bipm.org/en/cgpm-2026) ·
[English resolution](https://www.bipm.org/en/cgpm-2026/resolution-5) ·
[English DOI](https://doi.org/10.59161/CGPM2026RES5E) ·
[Official French resolution](https://www.bipm.org/fr/cgpm-2026/resolution-5) ·
[French DOI](https://doi.org/10.59161/CGPM2026RES5F)

| Policy reference | SHA-256 of fetched bytes |
| --- | --- |
| CGPM 2026 Resolution 5, English HTML | `5168460ed3755c2b00fe7ec884c465a4b25be76934060d13672ce94d2e05d73a` |
| CGPM 2026 Resolution 5, French HTML | `ddf91949d748270ecc4366a440306097c9ee4241ece6ec8cfd06cd6fa79816ed` |
| CGPM 2022 Resolution 4, English HTML | `3fada4553d11ebc8559caecd53df1c4d096ba710486a4fecb97112f9002a4112` |
| CGPM 2018 Resolution 2, English HTML | `8a83840bab70283cd2796b77aa7fc4101fd281ec755aa0bab0436d65656e1b04` |
| [ITU-R TF.460-6, English PDF](https://www.itu.int/dms_pubrec/itu-r/rec/tf/R-REC-TF.460-6-200202-I!!PDF-E.pdf) | `cfe0ea6c3052ce6311085161a550d289937c8bd4bb258c6f402c371c1252e679` |

The model records the effective **date** in `resolution5EffectiveDay`
and the numerical bound in `resolution5Tolerance`. The resolution
sets the effective date and tolerance. Operational leap decisions
come from IERS bulletins. The model takes the physical period and the
UT1 − UTC function as inputs to `WithinTolerance`. Determining that
period on the TAI axis requires a justified UTC offset at the boundary.
The model has no table of future leaps or physical UT1 prediction.

`NoAdjustmentsFrom` is a separate schedule predicate that excludes both
signs on or after a given transition day. `unit_adjustment_within_hour`
shows why the magnitude bound alone cannot imply that predicate, using a
continuous reference coordinate and a synthetic signed one-step projection.
`sameAdjustments_c72_iff` requires agreement on the baseline and every
change through the observed last insertion, plus zero changes after it.
An assumed freeze starting at a later effective date therefore still needs
agreement across the intervening days. Equality is of the represented
adjustments, independent of expiry and provenance. It determines the sharp
map. `lastInsertion_of_agreesThrough` needs only that subsequent changes
exclude positive insertions. A synthetic later deletion demonstrates that
the last positive insertion can be preserved while the schedule differs.

## Smears and neighboring APIs

Use `Schedule.linearRamps` for clamped linear interpolation and
`smoothRamps` for a C∞ profile from Mathlib's `Real.smoothTransition`.
Both accept nonnegative durations before and after each physical
transition midnight, with strictly positive total width. They apply
the same signed correction as the sharp clock after the window. A
regression separates their readings one quarter of the way into a
common window. The smooth summed correction is C∞ even with overlap.
The existing `Schedule.smear_eq_sharp_off_windows` gives agreement outside
all windows. Disjoint windows give a worst-case bound of one nominal
second on the history domain. With overlap the existing bound counts
active windows. Strict monotonicity uses `Schedule.smear_strictMono` and
its signed upper-slope hypothesis, with the existing reciprocal-width
sufficient condition for linear ramps.

The UnixClock conventions from #4311 supply both the underlying sharp
clock and the window API. #4317's Linux, Google and Java one-event profiles
have their own edge conventions. The generic smooth ramp here represents
no vendor profile. `Numeric.TimeZone.Named` consumes nominal Unix ticks;
physical conversion and exact tick representation are upstream.
`Formats.TZif` accepts v2/v3 transition blocks with zero leap records in
both headers. The versioned IERS tables are separate from zone data.
[UnixClock #4311](https://github.com/hiloopai/silmaril-lean/pull/4311) ·
[UnixProfiles #4317](https://github.com/hiloopai/silmaril-lean/pull/4317) ·
[Named zones](time-zone-rules.md) · [TZif profile](tzif.md)

## Checks

```sh
lake build --wfail +Silmaril.Numeric.LeapAdjustment.Tests \
  +Silmaril.Numeric.UnixClock.Tests +Silmaril.Numeric.UnixProfiles.Tests \
  +Silmaril.Numeric.TimeZone.Named.Tests +Silmaril.Formats.TZif.Thms
make check CHECK_TARGETS='+Silmaril.Numeric.LeapAdjustment.Tests'
```

The sources can be cross-checked by converting IERS C 72 MJD rows and
IANA C 71 NTP rows to epoch-day/offset pairs. Subtract MJD 40587 from
the C 72 day and subtract 25567 from the C 71 whole-day quotient.
The 28 pairs, including the baseline, match the Lean table. The real
clock definitions do not fetch anything at runtime.
