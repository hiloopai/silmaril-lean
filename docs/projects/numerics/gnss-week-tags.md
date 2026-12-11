# Nominal GNSS week and day tags

Import `Silmaril.Numeric.GNSS.Thms` for exact coordinate round trips, decoded
signal fields and checked rollover. `WeekTime` stores a signed full week and
an exact real TOW in [0, 604800). Splitting uses the mathematical floor, so
GPS −0.5 s splits into week −1, TOW 604799.5 s. A decoded integral TOW count
embeds exactly at the full week of its reference event.

| Nominal axis | Week-zero UTC label | Week-zero TAI reading (s) | Epoch-relative reading from GPS seconds `g` |
| --- | --- | ---: | --- |
| GPS and QZSS | 1980-01-06 00:00:00 | 315964819 | `g` |
| Galileo GST | 1999-08-21 23:59:47 | 935280019 | `g − 619315200` |
| BeiDou BDT | 2006-01-01 00:00:00 | 1136073633 | `g − 820108814` |

The TAI readings include the IERS TAI − UTC offsets of 19, 32 and 33 s
respectively. The implementation reuses the signed conventional GPS/TAI
coordinate and the existing leap schedule. The epoch differences are shifts
between nominal origins. Broadcast offsets refer to live system time
realizations and require separate data. The GNSS coordinates extend
mathematically before week zero. [TimeScale][scales] · [UnixClock][clock] ·
[IERS leap-second table][leaps]

## Decoded week fields and TOW

Pass a field-specific residue and the caller's full-week interval
`[start, stop)` to `WeekResidue.lift`. It returns no match, the unique
matching week, or the first two matches in an ambiguous era. A width at most
one modulus guarantees at most one match. GPS seconds 619315200 and
1238630400 start weeks 1024 and 2048, both with LNAV residue 0. The eras
[1024, 2048), [1025, 2048) and [1024, 2049) respectively yield week 1024,
no match, and ambiguity between 1024 and 2048.

| Signal | Week field | TOW field and reference event |
| --- | --- | --- |
| GPS LNAV | 10 low bits at the start of the CEI data set transmission interval | HOW count in 6 s steps, tagging the start of the next subframe. A zero HOW count takes the next week given the full week of the subframe carrying it. [IS-GPS-200N §§3.3.4, 6.2.4, 20.3.3.2 and 20.3.3.3.1.1][gps] |
| GPS CNAV | 13 low bits at the start of the CEI data set transmission interval | Week rollover only in this API. [IS-GPS-200N §30.3.3.1.1.1][gps] |
| Galileo OS | 12 bits of GST | Integral seconds 0–604799. WN and TOW refer to the page boundary defined by the ICD. [Galileo OS SIS ICD 2.2 §5.1.2 and table 69][galileo] |
| BeiDou B1C | 13 bits in B-CNAV1 subframe 2 | Hour of week in subframe 2 and 18 s counts within the hour in subframe 1. SOH tags the beginning of the current subframe 1. [B1C ICD 1.0 §§3.3 and 7.3][b1c] |
| BeiDou B2a | 13 bits in B-CNAV2 message type 10 | 3 s counts of week in all message types, tagging the current frame preamble. [B2a ICD 1.0 §§3.3 and 7.3][b2a] |
| QZSS LNAV | 10 bits in subframe 1 | HOW uses 6 s steps and tags the start of the next subframe. QZSST shares the nominal GPS origin and the 19 s TAI calendar offset. [IS-QZSS-PNT-006 tables 4.1.2-3 and 4.1.2-4, §5.1][qzss] |

GPS LNAV HOW and the CEI week field refer to different events. The caller
supplies the full week of the containing subframe for HOW rollover. The
GPS SPS performance standard gives a SIS UTC-offset-data accuracy statistic
in table 3.4-4 and a SIS-only time-transfer statistic under representative
user conditions in table 3.8-3. Receiver solution accuracy also depends on
receiver and propagation errors. [GPS SPS Performance Standard, April 2020][sps]

Galileo GGTO is Galileo − GPS. Its 6-bit reference week is within ±31 weeks
of the full GST week at broadcast, so `galileoGGTOEra` spans 63 weeks. A
tuple with all four GGTO fields set to all ones signals unavailable GGTO.
Presence depends on the navigation page or word, including F/NAV page 4
and I/NAV word 10. B1C separates UTC parameters from BGTO, which has sign
BDT − identified GNSS. BGTO ID 000 means unavailable and 100–111 are
reserved. QZSS specifies separate GNSS and UTC offset algorithms. This
API covers the Galileo reference week and B1C identifier availability.
[Galileo §§5.1.7–5.1.8 and tables 33, 51 and 76][galileo] ·
[B1C §§7.12–7.13][b1c] · [QZSS §§5.11–5.12][qzss]

## Legacy GLONASS and NavIC scope

The GLONASS API relabels UTC nominally by +03:00 with a caller-supplied
`UnixClock.Schedule`. An inserted UTC 23:59:60 becomes next-day 02:59:60,
distinct from 03:00:00 at UTC midnight. The legacy ICD uses UTC(SU)
as the system reference. Its `tK` tags the frame start in satellite time and
`tb` identifies an interval whose midpoint is the immediate data reference.
`NT` is the current day of the four-year interval and starts at 1 in the
Appendix A conversion despite the table's encoded range including 0.
`NA` is the almanac day, `N4` counts four-year intervals from 1996, and
`KP` announces the upcoming leap correction in GLONASS-M. These field
decoders, a realized UTC(SU) conversion, and CDMA profiles are outside scope.
[Legacy ICD 5.1 §§3.3.3, 4.4–4.5 and A.3.1.3][glonass]

NavIC inventory only. Legacy SPS uses a 10-bit week and a next-subframe 12 s
TOW count with the ICD's 1–50400 convention. L1 SPS uses a 13-bit week,
two-hour interval-of-week and 18 s message intervals within it. Both ICDs
state the nominal zero at 1999-08-21 23:59:47 UTC. [IRNSS SPS 1.1 §§5.7
and 5.9.1.2][navic] · [NavIC L1 SPS 1.0 §§5.6 and 6.2.1–6.2.1.3][navic-l1]

Outside scope are live offset polynomials, correction and receiver accuracy
claims, other message families, waveform processing and bitstream decoding.

```sh
lake build --wfail +Silmaril.Numeric.GNSS.Tests +Silmaril.Numeric.TimeScale.Tests +Silmaril.Numeric.UnixClock.Tests
```

| Source edition | SHA-256 |
| --- | --- |
| [GPS IS-GPS-200N, 2022-08-01][gps] | `54ec544bfe7e6acd97daaa1de0ca248e5abec6b418f23c1a69991e5c7bcf749a` |
| [GPS SPS PS, fifth edition, 2020-04][sps] | `908dc28561b9b16d5a033a830fccc4ec1cf39f1881e3d0212070e25d6e71c556` |
| [Galileo OS SIS ICD 2.2, 2025-11][galileo] | `1ca51b26c970140d2a5fd932fdf6086e5dcf945cbe216ccb081c300136504671` |
| [BeiDou B1C 1.0, 2017-12][b1c] | `a297befc287fe4598735ccc99246c58e299375d79770a788538123ed4a20d137` |
| [BeiDou B2a 1.0, 2017-12][b2a] | `50e1b2b80181dc1d3fe4f8a9b154953d32a8e157316c09fb90e02d2954b11880` |
| [IS-QZSS-PNT-006, 2024-07-11][qzss] | `ed8097704f2335180aba8cbf5d4a5240518674eeb4d8ba7e752856a3cfbc49fb` |
| [GLONASS L1/L2 ICD 5.1, 2008][glonass] | `5c6226de34720656f8d195b7132a3778a7c377d263bb50954c0c581ff08cd3e0` |
| [IRNSS SPS ICD 1.1, 2017][navic] | `321573a6903ebc5d7392a1baa26795ccd6997100449cb79836f849498ea8216f` |
| [NavIC L1 SPS ICD 1.0, 2023-08][navic-l1] | `ad534a52f5eda610c11c7fbb4af6721680ee1f103f8df121b8d5a0dbd7c523c6` |
| [IERS Leap_Second.dat through Bulletin C 72, 2026-07][leaps] | `6cb6f5d4b819f2e568e25db4b0b26d89dedf031fdffb18bc94d40f4e94e268d7` |

[scales]: time-scales.md
[clock]: unix-clock.md
[gps]: https://www.gps.gov/sites/default/files/2025-07/IS-GPS-200N.pdf
[sps]: https://archive.gps.gov/technical/ps/2020-SPS-performance-standard.pdf
[galileo]: https://www.gsc-europa.eu/sites/default/files/sites/all/files/Galileo_OS_SIS_ICD_v2.2.pdf
[b1c]: http://en.beidou.gov.cn/SYSTEMS/ICD/201806/P020180608519640359959.pdf
[b2a]: http://en.beidou.gov.cn/SYSTEMS/ICD/201806/P020180608518432765621.pdf
[qzss]: https://qzss.go.jp/en/technical/download/pdf/ps-is-qzss/is-qzss-pnt-006.pdf
[glonass]: https://www.unavco.org/help/glossary/docs/ICD_GLONASS_5.1_%282008%29_en.pdf
[navic]: https://www.isro.gov.in/media_isro/pdf/SateliteNavigation/irnss_sps_icd_version1.1-2017.pdf
[navic-l1]: https://www.isro.gov.in/media_isro/pdf/SateliteNavigation/NavIC_SPS_ICD_L1_final.pdf
[leaps]: https://hpiers.obspm.fr/iers/bul/bulc/Leap_Second.dat
