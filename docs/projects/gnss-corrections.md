# GNSS code corrections and augmentation admission

`Silmaril.Science.GNSS.Corrections.{Defs,Thms}` uses the receiver core's
clock-indexed `Instant` and `Observation`. A stage returns a signed adjustment
in metres with its source, or a rejection. `Stage.apply` returns the adjusted
observation, with only the code measurement changed, and its source.
Composition runs the second stage on the first adjusted
observation and returns the combined adjustment with both sources in stage
order. Either rejection stops the chain. A caller composes corrections for
distinct modeled terms and supplies a common reception epoch for the chain.

QZSS PNT provides ranging signals and navigation data for positioning.
QZSS SLAS uses L1S to deliver differential code corrections for eligible
GPS and QZSS observations. CLAS uses L6 to deliver Compact SSR. EGNOS SoL
broadcasts GPS corrections and integrity data on GEO signals and excludes GEO
ranging under the cited edition.

## Decoded SLAS L1S

The profile takes one GPS or QZSS L1 C/A code observation. The adapter attaches
the actual signal and the per-SV navigation issue, health and elevation used
with that observation. It selects the L1S transmitting PRN and monitoring
station using receiver state and MT47, assembles the current MT48/49/51
snapshot for that stream, and supplies the received MT50 records. It decodes
the ordered mask rows and resolves issue-number wraparound when assembling the
snapshot. It normalizes reception times into the observation clock and
supplies the per-SV history assessment for service availability, MT0 test
inhibition and any outstanding exclusions from MT50's sentinel or MT51.
Missing history is treated as suppressed.

- The stage selects the unique latest MT50 by completed reception time within
  the supplied transmitter and station. Empty selection or a tie at the
  latest instant rejects. A selected record that fails validation rejects
  without fallback.
- MT48, MT49 and MT51 must come from the same transmitter as the selected
  MT50. Reception cannot precede observation emission. The profile uses
  receiver-observed ages from each message's own completed reception and
  half-open windows `[0, 60 s)` for MT48/49/50 and `[0, 30 s)` for MT51.
  Future epochs and exact expiration reject.
- The IODP of MT48, MT49 and MT50 and the IODI of MT49 and MT50 must agree.
  The MT49/50 selection lists must agree in MT48 order and contain the target
  SV. The per-SV MT49 issue must match the IODE of the broadcast ephemeris
  used for the observation.
- The stage requires clear history, healthy navigation and monitoring station,
  explicit MT51 health for the SV, and elevation above 5°. The signed PRC is
  in steps of 0.04 m. An absent PRC, the reserved value −2048 (−81.92 m), or
  a value outside the signed 12-bit range rejects.
- Success retains the four decoded message references (L1S transmitter,
  capture identifier and receipt time), station, target and issues.
  Formula 5.5-1 adds the signed PRC, so a synthetic raw code of 20,000,000 m
  with −3.20 m becomes 19,999,996.80 m.

The error bound takes an ideal raw code and an ideal signed correction.
The absolute error relative to their sum is at most the supplied raw-code
error plus the supplied correction error. For example, an ideal raw code
with a modeled bias and an ideal correction equal to the negative bias
give the unbiased ideal target. The composition theorem identifies the
sequential output, whose error is bounded by the raw-code error plus both
correction errors. The caller supplies the numerical bounds from an external
error model.

## CLAS and EGNOS profiles

- **CLAS freshness.** The orbit and clock messages use their own header
  epochs on normalized QZSST. Under the half-open policy an age of 10 s
  expires the clock correction and leaves the orbit correction fresh.
  Freshness is one precondition. Compact SSR use also requires compatible
  satellite, signal and cell masks and IOD SSR, and service alert and quality
  handling. Applying SSR would require the broadcast orbit and clock model
  and projection of the orbit correction into range. This profile evaluates
  freshness only.
- **EGNOS admission.** The per-satellite gate requires GPS and upstream
  evidence of usable corrections and integrity data. The APV-I gate
  independently takes computed HPL and VPL and requires both to be
  nonnegative and strictly below HAL 40 m and VAL 50 m. A pair of (39, 49) m
  passes and (40, 49) m rejects. The theorem relating admission to position
  errors assumes the two protection-level bounds. APV-I's 10 s time-to-alert
  requirement is recorded as a constant. Establishing integrity risk or
  time-to-alert compliance requires a receiver trace and fault model.

The profiles start from decoded data and upstream checks. Full bit decoding,
CRC/FEC, station selection and history tracking, coordinate/clock conversion,
CLAS correction application, SBAS correction and protection-level computation,
service-region performance, risk, and an estimator are outside this phase.

## Sources

Editions and SHA-256 of the public PDFs checked on 2026-11-30.

- **IS-QZSS-PNT-006, 2024-07-11.** §3.1.1 and §4.1 describe the PNT
  signals and LNAV. SHA-256
  `ed8097704f2335180aba8cbf5d4a5240518674eeb4d8ba7e752856a3cfbc49fb`.
  [PNT-006](https://qzss.go.jp/en/technical/download/pdf/ps-is-qzss/is-qzss-pnt-006.pdf)
- **IS-QZSS-L1S-009, 2026-02-20.** §4.1.1.2/Table 4.1.1-2 supplies message
  lifetimes. §§4.1.2.3 and 4.1.2.6–4.1.2.10 give test mode,
  station/PRN mask, issue, PRC and health data. §§5.4–5.5 give the
  use checks and Formula 5.5-1. SHA-256
  `26acfb4b803990a1f72beab6e6a3c0fda161cff2255aa3277738206724877b73`.
  [L1S-009](https://qzss.go.jp/en/technical/download/pdf/ps-is-qzss/is-qzss-l1s-009.pdf)
- **IS-QZSS-L6-008, 2026-03-18.** Table 4.1.1-3 gives the nominal
  Compact SSR periods from the header epoch. §4.1.2.2.2 defines mask and
  IOD SSR linkage. §5.4 describes alerts and quality indicators. SHA-256
  `c7de5e845bdac6815350a717cd486d04ddddd25c09edcc4099a3bef48140a1ff`.
  [L6-008](https://qzss.go.jp/en/technical/download/pdf/ps-is-qzss/is-qzss-l6-008.pdf)
  · [QZSS specification and service index](https://qzss.go.jp/en/technical/ps-is-qzss/ps-is-qzss.html)
- **EGNOS Safety of Life for Aviation SDD, issue 3.6 (2024-09-09).**
  §4.1.2 and footnotes 16–17 specify GPS augmentation and the lack of
  GEO ranging. §6.2 Table 7 and Appendix B give alert limits,
  time-to-alert and the role of protection levels. SHA-256
  `9d5c9e48a2b71a9bb0e21000bdb4a8a5dea8ea1bbf78b83dedbc720688a48a3a`.
  [Issue 3.6 PDF](https://www.gsc-europa.eu/sites/default/files/sites/all/files/EGNOS-SoL-SDD_in_force.pdf)
  · [EGNOS SoL document index](https://www.gsc-europa.eu/electronic-library/programme-reference-documents/egnos-in-force/sol)

## Checks

```sh
lake build --wfail +Silmaril.Science.GNSS.Tests +Silmaril.Science.GNSS.Corrections.Tests
make check CHECK_TARGETS='+Silmaril.Science.GNSS.Tests +Silmaril.Science.GNSS.Corrections.Tests'
```
