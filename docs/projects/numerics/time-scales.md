# Civil and astronomical time scales

The examples and source pins use evidence available as of **25 March 2026**.

Import `Silmaril.Numeric.TimeScale.Thms` for the [definitions][defs] and
[conversion laws][thms]. A reading is tagged by scale and uses exact real
seconds. The interface is a noncomputable Lean model, like
[`UnixClock`](unix-clock.md).

| API | Coordinate and relation |
| --- | --- |
| `TAI` | SI seconds from 1970-01-01 00:00:00 TAI, the existing `UnixClock` axis |
| `taiGPS` | Signed conventional GPS seconds from 1980-01-06 00:00:00 UTC, the TAI reading 315964819 s. With both calendar origins set to 1970, conventional GPS reads 19 s behind TAI. |
| `gpsSystem?` | GPS system realization on the GPS epoch axis. Adds a supplied GPS(system) − GPS(conventional) correction and requires a covered instant at or after the epoch. |
| `taiTTTAI` | TT(TAI) calendar seconds, obtained by adding exactly 32.184 s to TAI. |
| `ttBIPM?` | TT(BIPM) calendar seconds for a specified edition. Adds that edition's TT(BIPM) − TT(TAI) correction. |
| `EarthOrientation.ut1?` | UT1 calendar seconds, obtained by adding a supplied UT1 − TAI value. |
| `CircularT.utcLab?` | UTC(k) nominal calendar seconds for the specified laboratory. Subtracts the tabulated UTC − UTC(k) value from the UTC reading. |

Each calendar coordinate has zero at its own 1970-01-01 midnight reading.
The scale relation determines the physical correspondence between origins.
The conventional GPS zero is aligned to 1980-01-06 00:00:00 UTC. Its TAI
reading combines 315964800 nominal seconds from 1970 and the then-current
TAI − UTC offset of 19 s. IS-GPS-200N §3.3.4 references UTC(USNO) for the
GPS system realization's epoch and describes control-segment drift and
broadcast corrections.
The signed `taiGPS` equivalence expresses the conventional relation over
the whole mathematical axis. The physical system path requires supplied
correction data. Circular T §4 reports UTC relative to GNSS-broadcast
**predictions of UTC**, a different quantity from the GPS system correction.
[IS-GPS-200N §3.3.4][gps] · [IANA tzdata 2026a leap table][leap] · [Circular T 450][cirt]

TT is a geocentric time coordinate. TT(TAI) is its conventional atomic
realization throughout this model. The 1977 continuity convention specifies
an exact tie at 1977-01-01 00:00:00 TAI. For TT(BIPM25), column 3 of the
edition file is TT(BIPM25) − TAI − 32.184 s, in microseconds. Divide that
column by a million before supplying it as the additive correction.
[26th CGPM Resolution 2 (2018)][cgpm] · [IERS Conventions (2010), ch. 10 and glossary][tn36] · [TT(BIPM25)][ttbipm]

## Leap policy, samples and estimates

Supply `UTCData` with a source identifier, revision, ordered half-open TAI
window and a `UnixClock.Schedule`. Within the window, the existing schedule
validates `CivilLabel`, including an inserted second or a deleted second.
`UTCData.roundtrip` proves the two partial UTC/TAI conversions are inverse
where defined. The caller is responsible for the provenance and validity of
the input policy. Pre-1972 fractional steps and rate changes are outside
the step-UTC model. The examples instantiate two constant-offset schedules
with one UTC day of support each:

| UTC day | TAI − UTC | Half-open TAI window (seconds) | Evidence available by the cutoff |
| --- | --- | --- | --- |
| 1980-01-06 | 19 s | `[315964819, 316051219)` | [IANA tzdata 2026a, `leap-seconds.list`, 1980-01-01 row][leap] |
| 2025-06-03 | 37 s | `[1748908837, 1748995237)` | [IERS Bulletin C 71, 6 January 2026][bulc] |

Bulletin C 71 also announces that June 2026 ends without a leap second.
Main's Bulletin C 72 snapshot is dated 6 July 2026, after the evidence cutoff.
[IERS Bulletin C 71][bulc]

`UTCData.toTAIOfTicks?` decodes the existing nominal Unix ticks as ordinary
UTC fields before applying the step schedule. It accepts normalized
`ISO8601.OffsetDateTime.utcTicks` from the existing datetime profile and
preserves exact fractional ticks. Use `CivilLabel` directly for 23:59:60.
Named zones resolve nominal wall times before this handoff and retain the
usual gap and fold behavior. The [checked example][tests] takes the Unix
second stamp `315964800` through UTC to GPS zero and TT(TAI)
`315964819 + 32.184` s. [ISO 8601 datetime profile](iso8601-calendar-profile.md) ·
[Named-zone transitions](named-zone-transitions.md)

`OffsetData` tags its quantity and carries an independent source, revision
and half-open TAI window. A published sample applies at its exact TAI epoch.
Between samples the caller may supply an interpolation, prediction or other
model, identified in the result. Missing data and epochs outside the window
yield `none`. The attached source identifies the offset product. The UTC
policy, when required, remains a separate argument.

- **Measured rotation.** The IERS Bulletin B §1 column is UT1 − UTC in
  milliseconds at 0 h UTC. Convert the UTC epoch to TAI and subtract
  TAI − UTC from the value in seconds using `UTCData.ut1MinusTAIOfUTC?`.
  Interpolate on this UT1 − TAI axis if the supplied method crosses a leap.
  `EarthOrientation.dut1?` recovers UT1 − UTC at the query instant.
  `BroadcastDUT1` applies the separate Bulletin D announcement, represented
  in tenths of a second, within its supplied effective interval and UTC
  support. For example, Bulletin D 146 was issued on 25 March 2026 and
  announced `DUT1 = 0.0 s` effective from 9 April 2026 at 00:00 UTC. The
  broadcast granularity is distinct from a UT1 error bound.
  [Bulletin B 450][bulb] · [Bulletin D 146][buld] · [ITU-R TF.460-6, Annex 1][tf460]
- **Laboratory clocks.** In Circular T §1 each lab row reports UTC − UTC(k)
  in nanoseconds at the indicated MJD, 0 h UTC. Convert the sample to
  seconds and subtract it. The checked NIST example uses −0.9 ns at
  MJD 60829, so UTC(NIST) reads 0.9 ns ahead of UTC at that epoch. The scalar
  output uses the same nominal calendar projection as step UTC, with a
  repeated coordinate during an inserted second. The TAI input identifies
  the instant. The published uncertainty columns are metrology statistics.
  [Circular T 450, §1][cirt]

The UT1 error theorem transfers a caller-supplied absolute error bound on
UT1 − TAI to the resulting UT1 reading in seconds at that same instant.
Source labels and window checks do not establish a physical accuracy bound.
Bulk table ingestion and interpolation are left to the caller.

## Historical ephemeris time

Historical ET was a dynamical argument originally tied to Newcomb's solar
theory and realized in practice through ephemerides and observations,
including lunar observations. ET0, ET1 and ET2 used successive versions
of the Improved Lunar Ephemeris with different constants or corrections
to the lunar theory. Converting a historical ET record requires
the named ephemeris or almanac, the realization and epoch used in that record,
and, for a link to UT1, the appropriate historical ΔT reconstruction with
its uncertainty. The 1977 continuity convention supplies no general historical
ET conversion. IAU's successors TDT/TT and TDB have distinct definitions.
JPL ephemeris arguments such as Tₑₚₕ and the SPICE use of “ET” for TDB
also require their own conventions. This interface leaves those historical
and barycentric conversions open. [Clemence (1948), pp. 169–179][clemence] ·
[Allen, historical Ephemeris Time chronology][allen] ·
[IERS Conventions (2010), Appendix B.3][tn36] · [NAIF SPICE Time Required Reading][spice]

## Source pins and check

| Snapshot | SHA-256 of published bytes |
| --- | --- |
| [IS-GPS-200N, 1 August 2022][gps] | `54ec544bfe7e6acd97daaa1de0ca248e5abec6b418f23c1a69991e5c7bcf749a` |
| [IANA tzdata 2026a source archive, 2 March 2026 UTC][leap] | `77b541725937bb53bd92bd484c0b43bec8545e2d3431ee01f04ef8f2203ba2b7` |
| [IERS Bulletin C 71, 6 January 2026][bulc] | `270d0321a11e87e375edccbed9760eefe86a204c1e38ef2d0a50dfe1e7d20adc` |
| [IERS Bulletin B 450, 1 August 2025][bulb] | `8efa8a7c2a7b12e275716c3ecd15116ad582686f34529143e41191951f7ec7c2` |
| [IERS Bulletin D 146, 25 March 2026][buld] | `6c18cf14a92ed50faa017344d6543a72b245df49c72f253c30ac247853ed9c4f` |
| [IERS Technical Note 36, 2010][tn36] | `fdb5b74c5a6135c9d20fd99191741e8b62ac8d712eb96f046e7eeb8fb4236f51` |
| [ITU-R TF.460-6, February 2002][tf460] | `cfe0ea6c3052ce6311085161a550d289937c8bd4bb258c6f402c371c1252e679` |
| [BIPM Circular T 450, 10 July 2025][cirt] | `84e490f90eb58cd49670336c69e869b11e2b1bf473f4800d924602fc323396ab` |
| [BIPM TT(BIPM25), 13 February 2026 file][ttbipm] | `57b97a91e36e952d30b6ad5a4abfa0d6faedc6afea45a3304b0e68e5d5ab978d` |
| [Clemence, Astronomical Journal 53, 1948][clemence] | `0e5283dea8d97381a2bf63ba353f64e8147f09863961a91474d96d2e4aaac8ac` |
| [Allen, time scales chronology, rev. 1.428, 21 January 2023][allen] | `d29b2b02a3f7cb0b639098732602b298b4b914fe9d8190a03cad991e18294180` |
| [NAIF SPICE Time Required Reading, 23 December 2021 revision][spice] | `025bd684a9997feca2f51a54550a52898e1d7686d500fee0e7b0ff3c9ebc54a1` |

The `leap-seconds.list` member of tzdata 2026a has SHA-256
`506e737d1a950148f0daed3c75a55ad497a0f2fa1a82661a361882dd8f4b2093`.

```sh
lake build --wfail +Silmaril.Numeric.TimeScale.Thms +Silmaril.Numeric.TimeScale.Tests
```

[defs]: ../../../Silmaril/Numeric/TimeScale/Defs.lean
[thms]: ../../../Silmaril/Numeric/TimeScale/Thms.lean
[tests]: ../../../Silmaril/Numeric/TimeScale/Tests.lean
[gps]: https://www.gps.gov/sites/default/files/2025-07/IS-GPS-200N.pdf
[leap]: https://data.iana.org/time-zones/releases/tzdata2026a.tar.gz
[bulc]: https://hpiers.obspm.fr/iers/bul/bulc/bulletinc.71
[bulb]: https://datacenter.iers.org/data/207/bulletinb.450
[buld]: https://hpiers.obspm.fr/iers/bul/buld/bulletind.146
[tn36]: https://iers-conventions.obspm.fr/content/tn36.pdf
[tf460]: https://www.itu.int/dms_pubrec/itu-r/rec/tf/R-REC-TF.460-6-200202-I!!PDF-E.pdf
[cirt]: https://webtai.bipm.org/ftp/pub/tai/Circular-T/cirt/cirt.450
[cgpm]: https://www.bipm.org/en/committees/cg/cgpm/26-2018/resolution-2
[ttbipm]: https://webtai.bipm.org/ftp/pub/tai/ttbipm/TTBIPM.2025
[clemence]: https://articles.adsabs.harvard.edu/pdf/1948AJ.....53..169C
[allen]: https://www.ucolick.org/~sla/leapsecs/timescales.html#ET
[spice]: https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/time.html
