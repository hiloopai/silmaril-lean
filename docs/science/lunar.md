# Geometric lunar phase

`Silmaril.Science.Astronomy.Lunar.Defs` takes an Earth, Moon and Sun snapshot
at one scale-tagged epoch. The three positions are in kilometers with a common
origin and axes. `Positions.ofEphemeris?` reads the three barycentric positions
from the shared TDB ephemeris and returns a snapshot in ICRS-oriented axes if
all three states are available. `Positions.geocentric` takes two
Earth-centered vectors. The caller supplies the epoch, axes and any
conversion between TT and TDB.

| Quantity | Definition |
| --- | --- |
| Elongation | Sun–Earth–Moon angle, in radians |
| Phase angle | Sun–Moon–Earth angle, in radians |
| Illuminated fraction | `(1 + cos(phaseAngle)) / 2`, for the projected spherical disk |
| Waxing indicator | Ecliptic north dotted with `(Earth→Sun) × (Earth→Moon)` |

Use `Positions.NonzeroRays` when evaluating elongation and phase together.
New Moon corresponds to a phase angle near π and full Moon to one near zero.
The finite Sun distance means that phase angle and elongation need not sum to
π. The waxing indicator is positive when the Moon's projected longitude
leads the Sun's by an angle in (0, π). Negative means waning in that
convention. A zero determinant leaves the sense indeterminate, including at
a vanishing projection. The ecliptic pole must be in the same right-handed
axes as the vectors. This convention classifies longitude phase using a
single snapshot. An instantaneous rate of change of illumination would
require time-dependent data.

The observations use simultaneous centers and parallel illumination of a
spherical disk. They omit light time, aberration, topocentric parallax,
an observer's horizon, and obscuration during eclipses.

## Low-order Moon

`lowOrderMoon` uses `Epoch .tt` and returns the geometric Earth-to-Moon vector
in mean ecliptic and equinox of date in kilometers. `lowOrderPositions` pairs
it with a caller-supplied Earth-to-Sun vector at the same instant and in the
same axes. The model retains the first six longitude and distance rows and
the first four latitude rows, the fundamental-argument polynomials, the
eccentricity factor and the distance constant of ERFA `moon98.c`. The
retained row with a single solar-anomaly multiplier carries one factor of
eccentricity. Angles from the source are in degrees, the distance
coefficients in meters, and the polynomial argument is TT Julian centuries
since numerical JD 2451545.0. The implementation converts to radians and
kilometers. Unwrapped longitude is equivalent in the real trigonometric
formulas. [ERFA v2.0.1 source at commit 9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3](https://github.com/liberfa/erfa/blob/9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3/src/moon98.c)

SHA-256 of `moon98.c` is
`8633f78b8ec33132743596700fd3ecfbb2ebcb4e886894e377556de9655d1237`.
The source implements Jean Meeus, *Astronomical Algorithms*, 2nd ed.,
Willmann-Bell, 1998, ch. 47, and cites the fundamental arguments of
Simon et al. The subset omits all other rows and additive corrections.
It supplies position in the ecliptic axes directly. ERFA's accuracy
statistics for its fuller model over 1950–2100 do not apply to this subset.
There is no certified date range or physical accuracy envelope for it.
[Simon et al., 1994](https://ui.adsabs.harvard.edu/abs/1994A%26A...282..663S/abstract)

## Error bounds

`vector_error_of_time` composes same-instant truncation error with a
reference displacement bound. For a body with truncation allowance ε and
displacement bound \(L|\Delta t|\), the resulting allowance is
\(\delta = \epsilon + L|\Delta t|\). Here \(\Delta t\) is the difference of
the reference epochs in days on one scale. The caller supplies the
same-instant comparison for the approximate model at its own scale and
the reference at the model instant. Bounds apply to coordinates measured
from one common origin across snapshots. For mean ecliptic of date, a
displacement bound includes the change in axes.

`phaseAngle_error_of_time` applies these allowances to each body. If
\(r_E\) and \(r_S\) are the reference Moon-to-Earth and Moon-to-Sun rays,
the bound in radians is

\[
\pi \left(\frac{\delta_E + \delta_M}{\|r_E\|}
          + \frac{\delta_S + \delta_M}{\|r_S\|}\right).
\]

Both rays must be nonzero in each snapshot. The proof uses the triangle
inequality for vector angles and bounds the angular distance between
directions by their normalized chord. This works through conjunction and
opposition, including cosine values ±1. `illuminatedFraction_error` gives
a fraction bound equal to half the angular allowance, using the
1-Lipschitz property of cosine. These theorems require the supplied
truncation and displacement hypotheses for the intended reference.

## Reproduce the DE440s cases

```sh
python3 -m venv /tmp/silmaril-lunar-venv
/tmp/silmaril-lunar-venv/bin/pip install -r tests/science/lunar/requirements.txt
curl -fL https://naif.jpl.nasa.gov/pub/naif/generic_kernels/spk/planets/de440s.bsp -o /tmp/de440s.bsp
/tmp/silmaril-lunar-venv/bin/python tests/science/lunar/reference.py /tmp/de440s.bsp
```

The verifier checks the kernel SHA-256
`c1c7feeab882263fc493a9d5a5b2ddd71b54826cdf65d8d17a76126b260a49f2`
before reading the nine TDB dates in the fixture. It reads SPK segments
`(0,3)`, `(3,399)`, `(3,301)`, and `(0,10)` in ICRF-oriented axes,
where 3 is the Earth–Moon barycenter, 399 is Earth, 301 is the Moon,
and 10 is the Sun. The reference subtracts the Earth center, applies
ERFA's IAU 2006 mean ecliptic-of-date rotation (`ecm06`) at TT, and
computes angles from the cross and dot products. TT is obtained from
geocentric `dtdb` with zero topocentric terms. [JPL DE440/DE441 paper](https://doi.org/10.3847/1538-3881/abd414) · [NASA NAIF kernel](https://naif.jpl.nasa.gov/pub/naif/generic_kernels/spk/planets/de440s.bsp) · [ERFA rotation](https://github.com/liberfa/erfa/blob/9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3/src/ecm06.c) · [ERFA time offset](https://github.com/liberfa/erfa/blob/9915ba38c9365f8b0738269b8c2ac1fdd5f8dee3/src/dtdb.c)

The comparison evaluates a Python transcription of the Lean orbit with
the same reference Sun. Across these dates the largest observed Moon
vector difference is about 1,300 km and the largest phase-angle difference
is about 0.147°. The longitude sense differs in the near-new and near-full
cases, where small longitude errors can cross a sign boundary. These
samples establish regression values for the specified dates; the Lean
error theorems are separate from the numerical evaluation.
[Reference fixture](../../tests/science/lunar/de440s-cases.json)

```sh
lake build --wfail +Silmaril.Science.Astronomy.Lunar.Thms
make check CHECK_TARGETS='+Silmaril.Science.Astronomy.Lunar.Thms'
```
