# Versioned leap adjustments

The evidence cutoff is **2026-03-25**. IERS Bulletin C 71 and the 2022
CGPM decision are the historical references. C 72 and the October 2026
CGPM Resolution 5 are later comparisons. The cutoff governs which
publications inform the model. Each table has its own validity window.
The source bytes cited here were retrieved on 30 November 2026. Printed
issue dates, vote records and release versions establish the chronology.

## Clocks and validity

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
expiry boundary. `History.mem_domain_iff` identifies these physical bounds
with the covered civil days. `History.taiMinusUTC?`, `History.sharp` and
`History.smear` restrict their answers to the physical window. Pre-1972 UTC
is outside the model.

## IERS evidence by 25 March 2026

The numbered IERS archive dates C 70 to 7 July 2025, C 71 to 6 January
2026 and C 72 to 6 July 2026. C 71 is therefore the latest issue by the
cutoff. The dated C 71 text has a bilingual masthead and an English
announcement. The issue date is printed in the document. The exact time
of publication and any decision or vote date are unspecified there.
A live latest-bulletin URL fetched later would represent a different
observation date.
[Numbered IERS archive](https://hpiers.obspm.fr/iers/bul/bulc/) ·
[C 70](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.70) ·
[C 71](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.71) ·
[C 72](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.72)

> NO leap second will be introduced at the end of June 2026.
>
> from 2017 January 1, 0h UTC, until further notice : UTC-TAI = -37 s

The first line is C 71's decision for the end of June. The second gives
its then-applicable offset. The separate IERS NTP table in IANA tzdata
2026a supplies the dated rows and a 28 December 2026 expiry. This expiry
is a property of the source table. It does not announce a decision for
the end of December. The NTP file's `#$` timestamp is 6 January 2026 at
11:14:18 UTC, its `#@` timestamp is the exclusive expiry, and the IANA
archive's English `NEWS` dates release 2026a to 1 March 2026 at
22:59:49 −08:00 (2 March UTC). Both the archive member and the pinned
Git commit yield the same bytes.
[IERS Bulletin C 71](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.71) ·
[IANA tzdata 2026a archive](https://data.iana.org/time-zones/releases/tzdata2026a.tar.gz) ·
[Pinned IERS table copy](https://raw.githubusercontent.com/eggert/tz/dd6be6d1558163517ec55c652efac70842c3b4cc/leap-seconds.list) ·
[Pinned IANA NEWS](https://raw.githubusercontent.com/eggert/tz/dd6be6d1558163517ec55c652efac70842c3b4cc/NEWS)

`iersC71` covers UTC midnights from 1 January 1972 inclusive to
28 December 2026 exclusive, or `[63072010, 1798416037)` on the TAI
axis. The C 71 file independently confirms the existing Lean constants:
TAI − UTC starts at 10 s and there are 27 positive adjustments. The last
one listed is the 31 December 2016 insertion. The following midnight
(1 January 2017, day 17167) starts at TAI − UTC = 37 s. C 52 announced
that insertion and gives the 23:59:59, 23:59:60 and 00:00:00 sequence.
“Until further notice” leaves future adjustments open.
[Bulletin C 52, 6 July 2016](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.52) ·
[Bulletin C 71](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.71)

| Evidence | SHA-256 of fetched bytes |
| --- | --- |
| [IERS Bulletin C 52](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.52) | `e798dcb63dce37d4411f58a7d47e62f5fc170724eb4fb0dd039324ca2894cab0` |
| [IERS Bulletin C 70](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.70) | `8663a26789efcbba0ba2f75ceac32fb5a61bf38747640f326d637e702a80c0a1` |
| [IERS Bulletin C 71](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.71) | `270d0321a11e87e375edccbed9760eefe86a204c1e38ef2d0a50dfe1e7d20adc` |
| [IANA tzdata 2026a archive](https://data.iana.org/time-zones/releases/tzdata2026a.tar.gz) | `77b541725937bb53bd92bd484c0b43bec8545e2d3431ee01f04ef8f2203ba2b7` |
| [IERS NTP table in IANA 2026a, English comments](https://raw.githubusercontent.com/eggert/tz/dd6be6d1558163517ec55c652efac70842c3b4cc/leap-seconds.list) | `506e737d1a950148f0daed3c75a55ad497a0f2fa1a82661a361882dd8f4b2093` |

## CGPM policy in force at the cutoff

The 26th CGPM's Resolution 2 (2018) defines TAI and describes UTC as
having the same rate and an integral-second offset. ITU-R TF.460-6
(2002), Annex 1 §§1.2 and 2, gives the step-era UTC–UT1 tolerance of
±0.9 s, both adjustment signs, month-end preferences and the IERS
announcement role. That was the relevant operational context in
March 2026.
[CGPM 2018 Resolution 2, English](https://www.bipm.org/en/committees/cg/cgpm/26-2018/resolution-2) ·
[ITU-R TF.460-6](https://www.itu.int/rec/R-REC-TF.460-6-200202-I/en)

On **18 November 2022** in the afternoon session, the 27th CGPM voted
by show of hands to adopt Draft Resolution D as Resolution 4, *On the
use and future development of UTC*. The bilingual proceedings give the
vote in §53 (printed pp. 201 and 389, PDF pp. 203 and 391). Belarus
abstained and the Russian Federation voted against. The exact day the
resolution HTML was first published is unspecified in the cited pages.
[27th CGPM proceedings](https://www.bipm.org/documents/d/guest/cgpm2022)

The adopted English translation says the CGPM

> decides that the maximum value for the difference (UT1-UTC) will be
> increased in, or before, 2035,

and asks the CIPM to

> propose a new maximum value for the difference (UT1-UTC) that will
> ensure the continuity of UTC for at least a century,

along with an implementation plan and a review period. The official
French resolution says

> décide que la valeur maximale pour la différence (UT1 - UTC) sera
> augmentée au plus tard en 2035

The decision sets a deadline for increasing the limit. Its adopted text
leaves the new value and implementation plan to the requested proposal.
This was the CGPM policy decision applicable at the cutoff.
[English Resolution 4](https://www.bipm.org/en/cgpm-2022/resolution-4) ·
[English DOI](https://doi.org/10.59161/CGPM2022RES4E) ·
[Official French Resolution 4](https://www.bipm.org/fr/cgpm-2022/resolution-4) ·
[French DOI](https://doi.org/10.59161/CGPM2022RES4F)

| Evidence | SHA-256 of fetched bytes |
| --- | --- |
| [CGPM 2018 Resolution 2, English HTML](https://www.bipm.org/en/committees/cg/cgpm/26-2018/resolution-2) | `8a83840bab70283cd2796b77aa7fc4101fd281ec755aa0bab0436d65656e1b04` |
| [ITU-R TF.460-6, English PDF](https://www.itu.int/dms_pubrec/itu-r/rec/tf/R-REC-TF.460-6-200202-I!!PDF-E.pdf) | `cfe0ea6c3052ce6311085161a550d289937c8bd4bb258c6f402c371c1252e679` |
| [27th CGPM proceedings, bilingual PDF](https://www.bipm.org/documents/d/guest/cgpm2022), ISBN 978-92-822-2288-1 | `bf9118d919c8b3bc60d80082fa98c45ac40caf775831b152baf756ed2452e4c9` |
| [CGPM 2022 Resolution 4, English HTML](https://www.bipm.org/en/cgpm-2022/resolution-4) | `b9520b68bdee806d7961a2669116dbb6320e4be1946ff79bbc251ac166a014af` |
| [CGPM 2022 Resolution 4, official French HTML](https://www.bipm.org/fr/cgpm-2022/resolution-4) | `3588b8ccf9683e9ae1b23a91fc477ea854c50454e22923bdcc594842d7dcbc28` |

### Draft proposal chronology

The later BIPM Draft Resolution C PDFs include a dated version history
on page 2. It records version 1 as published on **13 January 2026**.
The version 2 entry, dated **30 January 2026**, says “Draft Resolution C:
effective date of continuous UTC set on 20 May 2027”. The corresponding
French entry says “Projet de résolution C : date d’entrée en vigueur de
l’UTC continu fixée au 20 mai 2027”. This is retrospective evidence of a
proposal by the cutoff. The pinned PDFs carry a version history through
version 5 (13 July 2026) and contain the proposed 3,600-second value.
The January version 2 bytes could not be verified. The English document
URL with `?version=2.0` returned HTTP 404 and `?version=1.0` returned the
same bytes as the later PDF. The exact January wording about the hour
bound and the first publication time of version 2 are unverified.
[BIPM Draft Resolution C, English PDF](https://www.bipm.org/documents/d/guest/cgpm-2026-draft-resolution-c-en) ·
[BIPM Draft Resolution C, French PDF](https://www.bipm.org/documents/d/guest/cgpm-2026-draft-resolution-c-fr)

## Sources after the cutoff

IERS Bulletin C 72 is dated **6 July 2026**. Its bilingual masthead
precedes an English announcement that says “NO leap second will be
introduced at the end of December 2026.” The exact publication time and
any separate decision or vote date are unspecified in the text. Its
English-commented `Leap_Second.dat` table expires on **28 June 2027**.
This later table has the same signed rows as C 71. `iersC72` models its
later support `[63072010, 1814140837)`. C 72 supplied the existing
UnixClock transcription. `iersC71` reuses those shared row constants
after independent comparison with the March-available pinned IANA file.
`c71_sharp_agrees_c72` proves agreement on the earlier support.
[Bulletin C 72](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.72) ·
[IERS Leap_Second.dat](https://hpiers.obspm.fr/iers/bul/bulc/Leap_Second.dat)

The 28th CGPM meeting ran **13–15 October 2026**. The BIPM Day 3 agenda
scheduled voting on Draft Resolution C on **15 October**. The resolution
pages publish the adopted text as Resolution 5, *On the technical actions
needed to ensure the continuity of UTC*. The agenda establishes the
scheduled vote date. The actual vote date and time, and the webpages'
first publication dates, are unverified in the cited record. BIPM
identifies the French text as official.
[28th CGPM meeting and resolutions](https://www.bipm.org/en/cgpm-2026) ·
[Day 3 agenda](https://www.bipm.org/en/cgpm-2026/agenda-day-3)

The later adopted English text says “decides that”

> continuous UTC will become effective on 20 May 2027,
>
> the maximum value for the difference |UT1-UTC| will be 3 600 seconds
> (1 hour), ensuring the long term continuity for UTC for several centuries,

The official French text says “décide que”

> l’UTC continu entrera en vigueur le 20 mai 2027,
>
> la valeur maximale pour la différence |UT1-UTC| sera de 3 600 secondes
> (1 heure), ce qui assurera une continuité à long terme de l’UTC pendant
> plusieurs siècles,

Both BIPM resolution URLs returned HTTP 200 on 30 November 2026 and the
DOIs resolved to the corresponding language pages. These later artifacts
supply the scenario date and bound. They are subsequent to the March
cutoff, and the clauses give no concrete leap schedule. The HTML hashes
identify the fetched responses. Site markup can vary between requests.
[English Resolution 5](https://www.bipm.org/en/cgpm-2026/resolution-5) ·
[English DOI](https://doi.org/10.59161/CGPM2026RES5E) ·
[Official French Resolution 5](https://www.bipm.org/fr/cgpm-2026/resolution-5) ·
[French DOI](https://doi.org/10.59161/CGPM2026RES5F)

| Later evidence | SHA-256 of fetched bytes |
| --- | --- |
| [IERS Bulletin C 72](https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.72) | `310e172eadacacca3adf92cb9bd646fcc0d6320e35e996a106d2644ede3b52f0` |
| [IERS Leap_Second.dat through C 72](https://hpiers.obspm.fr/iers/bul/bulc/Leap_Second.dat) | `6cb6f5d4b819f2e568e25db4b0b26d89dedf031fdffb18bc94d40f4e94e268d7` |
| [Draft Resolution C, later English PDF](https://www.bipm.org/documents/d/guest/cgpm-2026-draft-resolution-c-en) | `1a1c4f77e9dede5d454950593a98fe90fa20fdcc8ce96a580c93dcf9206fdd57` |
| [Draft Resolution C, later French PDF](https://www.bipm.org/documents/d/guest/cgpm-2026-draft-resolution-c-fr) | `cae8b09eb010a7cf867a92ded36682ab046b240dfd80f2c24f7848326bd0bbbd` |
| [CGPM 2026 Resolution 5, English HTML](https://www.bipm.org/en/cgpm-2026/resolution-5) | `5168460ed3755c2b00fe7ec884c465a4b25be76934060d13672ce94d2e05d73a` |
| [CGPM 2026 Resolution 5, official French HTML](https://www.bipm.org/fr/cgpm-2026/resolution-5) | `ddf91949d748270ecc4366a440306097c9ee4241ece6ec8cfd06cd6fa79816ed` |

## Conditional adjustment policies

`LaterResolution5.effectiveDay` is the later scenario's Gregorian date.
A TAI boundary on that date requires a justified UTC offset.
`WithinTolerance` takes a bound, a physical period and a UT1 − UTC
function as inputs. `NoAdjustmentsFrom` excludes both signs on or after
a chosen transition day. `unit_adjustment_within_hour` shows the later
hour bound alone is compatible with either signed adjustment, using a
continuous reference coordinate and a synthetic one-step projection.

`sameAdjustments_c71_iff` requires agreement on the C 71 baseline and
every change through the observed last insertion, plus zero changes
after it. A hypothetical freeze starting at a later date still needs
agreement across the intervening days. Equality of the represented
adjustments determines the sharp map independently of expiry and source
metadata. `lastInsertion_of_agreesThrough` only excludes later
insertions, so a synthetic later deletion preserves the last positive
insertion while changing the schedule.

## Smears and neighboring APIs

Use `Schedule.linearRamps` for clamped linear interpolation and
`smoothRamps` for a C∞ profile from Mathlib's `Real.smoothTransition`.
Both accept nonnegative durations before and after each physical
transition midnight, with strictly positive total width. They apply
the same signed correction as the sharp clock after the window. A
regression separates their readings one quarter of the way into a
common window. `smoothSmear_contDiff` proves C∞ regularity even with overlap.
`Schedule.smear_eq_sharp_off_windows` gives agreement outside all windows.
The regression applies `Schedule.smear_worstError_le_one` directly on a
history's support using the shared disjoint windows. With overlap the core
bound counts active windows. `Schedule.smear_strictMono` uses its signed
upper-slope hypothesis, with the existing reciprocal-width sufficient
condition for linear ramps.
[UnixClock #4311](https://github.com/hiloopai/silmaril-lean/pull/4311) ·
[Core smear theorems](../../../Silmaril/Numeric/UnixClock/Thms.lean)

The datetime architecture points to `UnixProfiles.Integration` for named
software clocks. On a history `h`, use `h.smear (googleRamps h.schedule)`
or `h.smear (javaRamps h.schedule)` with the existing linear profiles,
and `linuxOn h.schedule h.domain` for the Linux step. The integration laws
identify these maps with their software counterparts on a single event.
`sharp_linux_insert_delta` gives their sharp-versus-Linux discrepancy on the
inserted second, and `oneEvent_worstErrors` gives exact pairwise software
errors when the supplied support contains the single event's full physical
noon-to-noon window. The C∞ ramp is a separate mathematical profile with
independently chosen durations.
[Datetime architecture #5527](https://github.com/hiloopai/silmaril-lean/pull/5527) ·
[Integration laws](../../../Silmaril/Numeric/UnixProfiles/Integration/Thms.lean)

`Numeric.TimeZone.Named` consumes nominal Unix ticks after physical
conversion and exact tick representation.
`Formats.TZif` accepts v2/v3 transition blocks with zero leap records in
both headers. The versioned IERS tables are separate from zone data.
[Named zones](time-zone-rules.md) · [TZif profile](tzif.md)

## Checks

```sh
lake build --wfail +Silmaril.Numeric.LeapAdjustment.Tests \
  +Silmaril.Numeric.UnixClock.Tests +Silmaril.Numeric.UnixProfiles.Tests \
  +Silmaril.Numeric.UnixProfiles.Integration.Thms \
  +Silmaril.Numeric.TimeZone.Named.Tests +Silmaril.Formats.TZif.Thms
make check CHECK_TARGETS='+Silmaril.Numeric.LeapAdjustment.Tests'
```

The as-of data can be checked by converting the pinned C 71 NTP rows
to epoch-day/offset pairs. Subtract 25567 from each whole-day quotient
to recover the Unix epoch day. The 28 pairs, including the baseline,
match the Lean table independently of C 72. For the later comparison,
subtract MJD 40587 from the C 72 days to recover the same pairs. The
real clock definitions do not fetch anything at runtime.
