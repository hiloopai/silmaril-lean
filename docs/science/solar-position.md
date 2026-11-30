# Low-order Sun position

`Silmaril.Science.Astronomy.Solar.Thms` exposes a low-order geocentric
Sun-centre model and the error propagation of its coordinate transformations.
`position` accepts Foundation's `Epoch .tt` and `Epoch .ut1`, each measured
in real days from the numerical Julian Date 2451545.0 on its own scale. The
caller supplies both for the same event. Polynomial arguments are TT Julian
centuries of 36,525 days. Earth rotation uses UT1 and the precession part of
GMST uses TT. Civil time, UTC/UT1 and TT/UT1 conversions, and Earth
orientation data are caller inputs. Given a `Position`, use
`rightAscension` and `declination` on `equatorial`, `hourAngle` on
`localSiderealRadians` and `equatorial`, and `altitude` and `azimuth` on
`horizontal`.

## Revision-pinned inventory

These two encyclopedia revisions are the inventory boundaries. The hashes
identify the UTF-8 wikitext returned by MediaWiki `action=query` with
`prop=revisions`, `rvprop=ids|content`, `rvslots=main` and the indicated
`revids`, with no extra newline appended.

| Revision | UTC date | Wikitext SHA-256 |
|---|---|---|
| [Position of the Sun, 1386341289](https://en.wikipedia.org/w/index.php?title=Position_of_the_Sun&oldid=1386341289) | 2026-11-18 | `23f4cbb06fcaa81020a32d3706b6dae15df6fada1a5b3d73b5df0b1180c6f635` |
| [Aberration (astronomy), 1388092340](https://en.wikipedia.org/w/index.php?title=Aberration_(astronomy)&oldid=1388092340#Solar_annual_aberration) | 2026-11-26 | `0a9533bd1eb9ad3592e4bd2c8bf9cb1a0c89d5c8ec59d2277e7fbdfe2544e53e` |

| Family in the revisions | Model boundary |
|---|---|
| 2010 *Astronomical Almanac*, p. C5, and the USNO shortcut | Days since J2000, linear mean longitude and anomaly, two sine harmonics for longitude, two cosines for radius, negligible latitude, and linear mean obliquity. The listed mean longitude is already aberration-corrected. Retained as an alternative source family. |
| Ecliptic, rectangular equatorial, and horizontal coordinates | The model uses a zero-latitude ecliptic ray and rotates it by mean obliquity. Quadrant-aware angle extraction returns RA and declination. The local sidereal meridian and north-positive latitude determine the geometric horizon. |
| Declination shortcuts | Calendar-day cosine with fixed tilt, Spencer's Fourier series, and an inverse-sine eccentric-orbit approximation are declination-only alternatives. The references also cover seasonal extrema and transit altitude. |
| NOAA/Meeus, Blanco-Muriel et al., and Reda–Andreas SPA | NOAA supplies the selected geometric orbit coefficients. Blanco-Muriel is a separate solar-vector approximation. SPA uses VSOP87-derived terms, nutation, distance-dependent aberration, topocentric parallax, and optional refraction. This model takes the SPA scalar aberration term. |
| Refraction, equation of time, and the analemma | Atmospheric elevation, the difference of apparent and mean solar time, and the fixed-local-time declination/equation-of-time locus are separate quantities. The horizon returned here is airless and geometric. |
| Ephemeris and calculator references | The revision links to JPL Horizons, IMCCE, SPA/NOAA calculators, and other implementations. The reproducible comparison below uses pinned ERFA rather than a live calculator. |
| Solar annual aberration and the linked light-time account | The solar case gives a nearly constant westward deflection of about 20.5 arcseconds. Its short-transit, circular-orbit approximation interprets the same first-order effect as the displacement during about 499 seconds at 1 AU. The pipeline applies one longitude correction and evaluates the orbit at the supplied observation TT. |
| Classical/relativistic explanations and other aberrations | The aberration revision describes general velocity-dependent aberration, its relativistic form, the relation to light-time, and distinct diurnal, secular and planetary cases. Only the solar annual longitude term is in this profile. |

## Coefficients and conventions

- NOAA's `calcGeomMeanLongSun`, `calcGeomMeanAnomalySun`,
  `calcEccentricityEarthOrbit`, `calcSunEqOfCenter`, and `calcSunRadVector`
  provide the geometric longitude and Earth–Sun distance. The time argument is
  TT and the model uses the unwrapped longitude. Both choices are explicit in
  Lean. NOAA's separate apparent-longitude function combines approximate
  aberration and nutation and is outside this profile.
  [NOAA GML main.js](https://gml.noaa.gov/grad/solcalc/main.js), SHA-256
  `3832956f24724eafacf9e18173b9299b1554d6252bed0784d9c9aca6d9f54856`.
  [NOAA calculation details](https://gml.noaa.gov/grad/solcalc/calcdetails.html),
  SHA-256 `3da7e18c6d2a9e4b0070214cdda1ab3d6fa02c3e700f0b4964982e355ce891ef`.
- JPL's published alternative uses fitted Keplerian elements. Its Table 1
  describes the Earth–Moon barycentre in the mean ecliptic and equinox of
  **J2000**, with nominal coverage from 1800 to 2050. Its origin, axes, and
  time interval matter when comparing it to a geocentric mean-of-date model.
  [JPL Approximate Positions of the Planets](https://ssd.jpl.nasa.gov/planets/approx_pos.html),
  SHA-256 `9f7b30ca81cc548a879565bb3f70e6899a38ff5877cb1ff16bb04892f9c4d742`.
- The signed correction is \( -20.4898^{\prime\prime}/R \), with \(R\) in AU.
  This enters exactly once, between geometric longitude and the ecliptic ray.
  A retarded orbit evaluation, another stellar-aberration operation, or NOAA's
  apparent longitude would change the model.
  [Reda and Andreas, NREL/TP-560-34302, revised 2008, equation (26)](https://doi.org/10.2172/15003974),
  [PDF](https://www.osti.gov/servlets/purl/15003974), SHA-256
  `1b9e2b6131d89ebc17fe4c047e64a0168143c949bfe6fafe06d856d651555cc2`.
- Obliquity, Earth rotation angle, and Greenwich mean sidereal time are the
  IAU 2006/2000 expressions in
  [ERFA obl06.c](https://github.com/liberfa/erfa/blob/9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3/src/obl06.c),
  [era00.c](https://github.com/liberfa/erfa/blob/9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3/src/era00.c),
  and [gmst06.c](https://github.com/liberfa/erfa/blob/9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3/src/gmst06.c).
  The Lean expressions for these angles remain unwrapped.
- The x-axis is the mean vernal equinox of date in both celestial frames.
  The ecliptic y-axis increases longitude, and the equatorial y-axis
  increases RA. The positive z-axis points toward the respective north
  pole. The equatorial direction uses the **mean** equator/equinox of
  date and aberration only. Foundation's ephemeris and orientation providers
  use ICRS-oriented barycentric states and GCRS-to-ITRS transforms. A
  comparison against these providers needs a consistent transformation to
  the mean date frames and the same correction convention.
- All angle arguments and outputs are in radians. RA, westward hour angle,
  and azimuth use the principal branch \((-\pi,\pi]\). Declination and
  altitude are signed elevations. Longitude is east-positive and geodetic
  latitude is north-positive. For local sidereal angle \(\theta\), the hour
  angle is \(\theta-\alpha\) modulo a turn. Azimuth increases from north
  toward east. The horizon rotates the geocentric ray into east, north, up.
  Topocentric parallax, nutation, polar motion, diurnal aberration, light
  deflection, atmospheric refraction, solar semidiameter, and atmospheric or
  terrain horizons are outside this profile.

## Checked propagation

The proofs treat the coefficients as exact rationals and the trigonometric
functions as real functions. The radius lies in \([0.98,1.02]\) AU when
\(|T|\le 2\) TT Julian centuries. This is a domain fact about the algebraic
model. The noon J2000 origin is numerical on each scale. The low-order
formula is total over real arguments, and its radius guard is available on
that interval.

- The chord between two unit-circle points measures longitude, RA, hour
  angle and azimuth error without a branch cut. On the ecliptic it is
  exactly the Euclidean distance between the two solar directions. The
  chord between representatives is bounded by their raw radian difference.
- If both input radii exceed a common positive lower bound \(m\), the
  aberration change is bounded by \(\kappa |R-R'|/m^2\), where \(\kappa\)
  is the positive correction at 1 AU in radians. Corrected longitude
  combines the geometric longitude chord and this radius contribution.
- The obliquity, meridian and latitude rotations preserve length. For each
  rotation, the output error is bounded by the input vector error plus the
  rotation-angle chord times the reference vector length. The local sidereal
  chord splits into an explicit UT1-day contribution, the TT precession
  chord, and site longitude. Site latitude affects only the final horizon
  rotation.
- A common positive lower bound \(m\) on the projected length guarantees RA,
  hour angle, or azimuth exists in both models. The angle chord is bounded by
  twice the vector error divided by \(m\), plus the sidereal chord for hour
  angle. The azimuth guard vanishes at zenith and nadir and the RA/hour-angle
  guard vanishes at the celestial poles. For declination and altitude the
  meridian-plane projection retains the full ray length, so both remain
  defined at the corresponding poles for any nonzero ray.

These are conditional perturbation theorems. Geometric orbit discrepancies,
orientation discrepancies and clock mismatches are supplied as errors in
their stated frames and units. They do not certify the physical accuracy of
the low-order orbit or mathematical validity of a conversion between scales.

## Reference cases

[reference.csv](../../tests/science/solar/reference.csv) compares a binary64
transcription of the Lean definitions with ERFA v2.0.1 at commit
`9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3`. ERFA `epv00` gives the
geometric Earth-to-Sun ray and the Earth's barycentric velocity, with TDB
obtained from TT using the geocentric `dtdb` term. `ab` applies the velocity
aberration once, `ecm06` and `pmat06` supply the mean date frames,
`gmst06` supplies Earth rotation, and `hd2ae` yields geometric elevation
and azimuth. `epv00` is an independent analytic ephemeris (the cases require
its status to be zero). ERFA's reference includes the small solar-potential
term of `ab`, uses a simultaneous heliocentric displacement, and retains
out-of-plane terms. The TT/UT1 pairs are synthetic fixtures, with
`UT1 = TT − (TT−UT1)/86400` in days.
[ERFA epv00.c](https://github.com/liberfa/erfa/blob/9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3/src/epv00.c)
and [ERFA ab.c](https://github.com/liberfa/erfa/blob/9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3/src/ab.c).

The 13 cases include perihelion and aphelion, both solstices, the March RA zero
crossing, a September crossing of the principal RA branch, near-vertical
rays, and dates on both sides of J2000. The largest sampled equatorial and
ENU direction separations are both about 23.47 arcseconds. The near-nadir
case has an azimuth residual of about 225 arcseconds with a ray separation
of about 21 arcseconds. The correction itself is about 20.15–20.84
arcseconds westward in these cases. Separations are spherical angles from
the vector cross product and dot product, and scalar residuals are model
minus ERFA reduced modulo a full turn. The cases exercise conventions and
sampled discrepancies. A physical error envelope would require separate
bounds over the entire claimed interval.

From the repository root, with Git, a C compiler and Python 3.8 or later:

```sh
solar_erfa="$(mktemp -d)"
git clone --quiet https://github.com/liberfa/erfa "$solar_erfa"
git -C "$solar_erfa" checkout --quiet 9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3
(
  cd "$solar_erfa/src"
  find . -maxdepth 1 -name '*.c' ! -name 't_*' ! -name erfaversion.c -print0 |
    xargs -0 sh -c 'cc -shared -fPIC -O2 "$@" -lm -o ../liberfa.so' sh
)
python3 tests/science/solar/reference.py "$solar_erfa/liberfa.so" --check
```

Omit `--check` to print the CSV. The check tolerances allow binary64
variation across toolchains and are fixture reproducibility tolerances.

The exact branch, singularity, and sign cases use Lean's real model:

```sh
lake build --wfail +Silmaril.Science.Astronomy.Solar.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/science/solar/GuardCases.lean
```
