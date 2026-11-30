# Civil and astronomical noon

Import `Silmaril.Science.Astronomy.Noon.Thms` for the generic model and
its proofs. The inputs are exact real seconds on an explicitly chosen
coordinate. A case identifies its civil date, site, zone, model, civil
candidate and solar event. The date and site types belong to the caller.

## Time and date conventions

A civil target is nominal local 12:00, for example a `TimeZone.CivilReading`
converted by `toWall?`. Each civil candidate has a reference instant and an
east-positive offset in seconds whose sum equals the target. Query the civil
rules at that wall reading, retain every supported preimage and record whether
coverage is complete for this target. An empty complete result is a gap. Two
distinct supported instants witness a fold even with partial coverage. An
empty result outside the data horizon leaves the existence of a candidate
undetermined. One supported candidate needs complete coverage before it can
establish uniqueness.

The reference coordinate `t` and the wall target must have compatible origins
and units. On an ordinary UTC-aligned chart, `UT1(t) = t + DUT1(t)` with
`DUT1 = UT1 − UTC`. For a continuous TAI coordinate shifted to agree with an
ordinary UTC label at an anchor, the correction is UT1 minus that shifted
coordinate. It agrees with DUT1 wherever the UTC-to-TAI offset equals its
anchor value. The duration difference is elapsed seconds when the common
coordinate measures elapsed SI seconds. Nominal Unix subtraction across a UTC
leap second is a label difference. `86400` is the solar-clock phase period.
Calendar, zone transition, UTC and UT1 input policy belong to the time APIs.

Longitude is east-positive. An explicit lift in degrees contributes `240`
seconds per degree. A signed integer day shift `k` chooses the solar phase
noon `civilTarget + k × 86400`. Changing the longitude lift by `360n` and the
shift by `n` preserves the event equation. Choosing a different shift with the
longitude fixed selects a different solar phase day. This matters near the
dateline. The caller supplies the intended association, such as an event in a
specified observation interval on the local date. A data provider must also
specify which time scale its solar input uses and how to evaluate it at the
same instant as `t`.

## Transit and decomposition

The phase model adds longitude, the UT1 correction and the equation of time
(EOT) to the reference coordinate. EOT is apparent solar time minus mean solar
time, expressed in seconds. The mean model uses zero EOT. For an event `a`,
the residual is phase at `a` minus the chosen solar phase noon. Each supported
civil instant `c` then satisfies

```text
c − a = longitudeSeconds − offset − k × 86400
        + UT1Correction(a) + EOT(a) − residual(a).
```

This signed difference is positive when civil noon occurs later. The
circular comparison reduces it modulo 86400 into `(-43200, 43200]`, with a
positive tie at half a turn. Use its absolute value for circular magnitude.
It discards whole turns and therefore cannot convey which date was associated.

`existsUnique_root` proves exactly one zero residual on a supplied closed
interval given continuity, strict increase and endpoint bracketing of the
phase. A frozen calculation instead evaluates both corrections at a supplied
sample and solves with those constants. The difference between the frozen
instant and the event is bounded by the changes in UT1 correction and EOT
between the sample and event plus the magnitude of the event residual. A zero
residual at a model root says the phase equation holds for that model. An
independently computed or observed upper meridian transit needs a stated
residual assumption to relate it to this phase model.

An upper meridian transit is a geometric event defined by the solar hour
angle. Visibility also depends on elevation, horizon, observing conditions and
any adopted refraction or solar-disc convention. An upper transit can occur
below the horizon during polar night. At zenith the azimuth is undefined even
if hour angle and transit are defined. At a geographic pole a meridian must be
specified before applying the phase model. The Lean model leaves transit
identification and visibility to its inputs.

## Civil adapter

Import `Silmaril.Science.Astronomy.Noon.Civil.Thms` to connect named-zone
candidates and supported time-scale data. `resolveNoon?` delegates to the
Gregorian wall reader and `NamedZone.resolveLocal`. It returns `none` for
an invalid date. `candidateSet` converts the complete list of covered
preimages to real seconds and accepts the caller's separate coverage
proposition. A covered-list result of `noSolution` therefore establishes a
civil gap only with a completeness argument for the wall reading.

For each candidate, `referenceAt?` asks `UTCData.toTAIOfTicks?` for the
physical TAI anchor and retains the UTC source. A deleted or unsupported UTC
label leaves the anchor unavailable. Translate the observation or model root
from TAI with `TAIReference.ofTAI` before comparing it with the civil
candidate. The affine translation preserves elapsed differences. A leap
second may change the difference between this coordinate and the ordinary
UTC labels elsewhere on the interval. Earth orientation stores UT1−TAI and
returns a sourced UT1 reading at the requested TAI epoch. The noon correction
subtracts the translated reference coordinate from that reading.
`EarthOrientation.dut1?` requires both a UTC offset and an Earth-orientation
value at the epoch, from a published sample or a supplied estimate. `TAIReference.ut1Correction_eq_dut1` identifies the
returned correction with that sourced UT1−UTC value when the TAI−UTC offset
at the sample equals the anchor's translation. The theorem
`TAIReference.ut1Correction_error_le` reuses the TimeScale same-instant error
bound to carry a supplied UT1−TAI error bound to the noon correction, in seconds.

`TAIReference.solarSample?` evaluates Earth orientation and the caller's
bounded `EOTProfile` at the same TAI instant. The result retains the UT1
source and sample origin. The EOT profile defines an explicit support on TAI
and an absolute bound valid over that support. The mean model uses
`EOTProfile.mean`. `SolarSample.model` freezes the two values for use with
`SolarModel.frozenNoon`. To compare with a supplied event and use the profile
bound, evaluate at that event and apply `signedDifference_abs_le_of_sample`
with an explicit phase residual bound. To solve a varying model throughout an
interval, use the root theorem with a model covering that whole interval.

The adapter fixture uses a synthetic transition that produces either a gap
or a fold at local 12:00. At one fold candidate a supplied UT1 correction
of +0.5 seconds and EOT of +60 seconds give a frozen apparent difference of
−3539.5 seconds at 0° longitude.

### Coverage with signed daylight saving

Import `Silmaril.Science.Astronomy.Noon.Civil.Coverage.Thms` for bounded
zone policies. `PolicySchedule.namedZone` resolves the same candidates as
any named zone. `mem_policyCandidates_iff` relates each candidate to the
base offset plus the signed saving actually in force at the candidate.
`policyCandidate_offset_bounds` uses `Rules.OffsetsWithin` to bound that
effective offset in nanoseconds. [Dated daylight saving policies](daylight-saving.md)

For a wall reading `w`, every preimage under reference rules with offset
envelope `[lo, hi]` lies in `[w.ticks − hi, w.ticks − lo]`. The completeness
proof requires the two sets of rules to agree on the named zone's support
and the whole closed candidate interval to lie inside that half-open
support. In particular, `w.ticks − lo` must be strictly before `stop`.
`referenceCandidates_gap_of_noSolution` then certifies a gap relative to
the supplied reference rules. If those rules have a finite horizon, a
broader gap claim requires evidence that the reference includes all possible
preimages of `w` in the intended model.

The coverage fixture checks a −1800 second saving that produces a noon
fold, the reverse change that produces a covered gap, and an empty result
with a reference preimage exactly at the exclusive stop.

```sh
lake build --wfail +Silmaril.Science.Astronomy.Noon.Civil.Coverage.Thms +Silmaril.Science.Astronomy.Noon.Civil.Coverage.Tests
```

### NOAA profile

Import `Silmaril.Science.Astronomy.Noon.Civil.NOAA.Defs` for
`EOTProfile.noaa`. Supply the TAI support and a function from each supported
TAI instant to its same-instant ordinal day, clock hour and leap-year flag
under your chosen calendar and clock convention. The support is further
restricted to valid field ranges. The builder uses
`EquationOfTime.noaaPublishedMinutes` times 60 and the proved five-term
coefficient envelope for the magnitude of that series.

`Civil.NOAA.Thms` also proves a separate error bound against a supplied
apparent-minus-mean phase at the event instant. `NOAAFit` carries a valid
same-instant calendar argument, a reference argument and coefficients, a
phase lift, a harmonic residual and the scalar branch guard. The exact
conversion uses `720 / π` minutes per radian. The printed formula's
`229.18` multiplier adds the upstream rounding term. Both bounds are
converted to seconds by multiplying by 60.

`TAIReference.noaa_frozenDifference_error_le` compares an event with a
frozen estimate from a supported `solarSample?` result. It adds the
same-instant printed-series error and a caller bound on the change in the
printed EOT estimate from the event to the sample. When the sample is taken
at the event, that change is zero. The civil mismatch error and the UT1
error at the event relative to the frozen value are separate caller bounds.
The event's noon phase residual in seconds is also separate from the
harmonic-fit residual in radians. [Equation-of-time guide](equation-of-time.md)

```sh
lake build --wfail +Silmaril.Science.Astronomy.Noon.Civil.Thms +Silmaril.Science.Astronomy.Noon.Civil.Tests +Silmaril.Science.Astronomy.Noon.Civil.NOAA.Thms +Silmaril.Science.Astronomy.Noon.Civil.NOAA.Tests
make check CHECK_TARGETS='+Silmaril.Science.Astronomy.Noon.Civil.Thms +Silmaril.Science.Astronomy.Noon.Civil.Tests +Silmaril.Science.Astronomy.Noon.Civil.NOAA.Thms +Silmaril.Science.Astronomy.Noon.Civil.NOAA.Tests'
```

## Extrema and examples

Supply the supported cases and restrict them with `inZones` for comparisons
among chosen sets of zone identifiers. Choose the signed or circular score
before taking absolute magnitudes. A nonempty set of cases with a uniform
upper bound has a least upper bound. A finite nonempty set attains its maximum.
A uniform bound with an attaining witness gives a maximum on any support.
For signed magnitudes, the triangle bound in `signedDifference_abs_le` can
supply the pointwise envelope after bounding the four terms on each supported
case. A maximum over captured cases gives a lower bound for the supremum on any
larger bounded support. Establishing a worst-case envelope requires hypotheses
on the full date, site, zone and model support.

`Noon.Tests` proves the maxima in this table over two synthetic dates at 5° E.
The fixed offset is zero, the seasonal offset is zero in winter and +3600 in
summer, and the apparent models use constant EOT of −300 in winter and +300 in
summer. UT1 correction is zero. The seasonal apparent winter capture alone
has maximum 900 seconds. The same tests check a dateline association and a
varying-EOT model whose frozen instant differs from its root.

| Zone set | Maximum mean magnitude (s) | Maximum apparent magnitude (s) |
| --- | ---: | ---: |
| Fixed only | 1200 | 1500 |
| Seasonal only | 2400 | 2100 |

`Noon.London2025` checks two Gregorian local noons with the existing
`TimeZone` candidate resolver. At the 0° meridian with UT1 correction set to
zero, the fixed UTC offset gives signed mean differences of 0 on both January
15 and July 15, 2025. The `Europe/London` schedule gives 0 and −3600 seconds,
respectively. Only the zone offsets and calendar dates in this comparison
come from real data. The fixture uses a mean-solar model with a stipulated
UT1 correction. It covers `[2025-01-01, 2026-01-01)` in nominal UTC and
transcribes the two 01:00 UTC transitions from IANA tzdata 2025b. The release
archive SHA-256 is
`11810413345fc7805017e27ea9fa4885fd74cd61b2911711ad038f5d28d71474`.
[IANA release](https://data.iana.org/time-zones/releases/tzdata2025b.tar.gz) ·
[Pinned Europe source](https://github.com/eggert/tz/blob/7e1145bfdb9630c127841dc8ce808a937a300938/europe)

To reproduce the offsets, extract the IANA archive and run the following from
the source directory.

```sh
mkdir zoneinfo
zic -d "$PWD/zoneinfo" europe
TZDIR="$PWD/zoneinfo" zdump -V -c 2025,2026 Europe/London
```

```sh
lake build --wfail +Silmaril.Science.Astronomy.Noon.Thms +Silmaril.Science.Astronomy.Noon.Tests +Silmaril.Science.Astronomy.Noon.London2025
make check CHECK_TARGETS='+Silmaril.Science.Astronomy.Noon.Thms +Silmaril.Science.Astronomy.Noon.Tests +Silmaril.Science.Astronomy.Noon.London2025'
```

For the solar-time convention and the UT1-based mean time reference, see
[USNO, The Equation of Time](https://aa.usno.navy.mil/faq/eqtime) and
[IERS Conventions (2010), Chapter 5](https://iers-conventions.obspm.fr/content/chapter5/icc5.pdf).
