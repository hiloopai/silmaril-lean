# DE440 ASCII position evaluation

`Silmaril.Science.Astronomy.Ephemeris.DE440` evaluates positional channels
of one caller-supplied DE440/LE440 ASCII record. It uses exact rationals for
the decoded decimal words, Julian date, normalized argument and coefficient
sum. The caller supplies the release words in their published order. File
intake and source authentication are outside the evaluator.

## Release and coordinates

GROUP 1030 covers TDB Julian dates 2287184.5 through 2688976.5, with
32-day records. GROUP 1050 gives each channel's one-based starting word,
count per component and subinterval count. The logical record has 1018
words, including its two TDB bounds. The evaluator checks width, record
span and alignment, then selects by subinterval, Cartesian component and
degree. Interior record and subinterval boundaries belong to the interval
on the right. At the release's final JD, the last record and subinterval
include their right endpoint at argument +1. A missing neighbouring record
at an interior boundary yields no result from the earlier record.

The 11 modeled channels are in kilometres in common ICRF3-aligned axes.
Positions are relative to the solar-system barycentre except the lunar
channel, which is relative to the Earth's geocentre. The Earth–Moon
barycentre is its own channel. Planet entries locate their planetary
systems. Angular and time-difference channels are outside this profile.
The release header fixes the numeric coverage. Civil date strings on
catalogue pages have separate rendering conventions.

The Foundation bridge rebases a rational TDB JD to days from JD 2451545
on the same TDB axis. It also assembles three supported direct barycentric
components in Foundation's Euclidean vector type. It rejects the
geocentric lunar channel for this bridge. A complete Foundation ephemeris
needs additional records, body mapping, velocity and Earth/Moon origin
handling. The table supplies neither an arbitrary-real-to-rational time
conversion nor a TT/UTC conversion.

## Error and external witness

For a common normalized argument in `[-1,1]`, the proved change in a
component is at most the sum of the absolute coefficient perturbations.
The proof relates the exact recurrence to Mathlib's Chebyshev polynomials.
The normalized argument, and therefore the selected polynomial section,
is fixed in this comparison. Changes to time, frame, origin or the
dynamical fit require separate bounds.

The external witness uses record 980 of `ascp01550.440`, with record
bounds JD 2318512.5 and 2318544.5. At JD 2318535.5, Mercury relative to the
solar-system barycentre, axis 3 in JPL numbering, selects zero-based
subinterval 2 at argument 3/4. Exact evaluation using the printed header
AU value agrees within `10^-14 AU` with the `testpo.440` row
`440 1635.11.01 2318535.5 1 12 3`. This is a comparison tolerance between
published artifacts. The exact ASCII header token
`0.149597870699999988D+09` gives 149597870.699999988 km per AU for this
comparison. The documented nominal value is 149597870.700 km.
[JPL export notes](https://ssd.jpl.nasa.gov/planets/eph_export.html)

The files stay external because bulk repackaging terms for the SSD ASCII
products were unverified. After retrieving the three artifacts below,
run this check from the repo root after building the DE440 headers. It
verifies their hashes and generates a temporary Lean regression from the
record and reference row. Regular tests use synthetic coefficients and
require no ephemeris download.

```sh
python3 scripts/de440/check_mercury.py /path/to/header.440 /path/to/ascp01550.440 /path/to/testpo.440
```

## Source pins

| Source and locator | SHA-256 |
| --- | --- |
| Park et al., *AJ* 161:105 (2021), §§2.1–2.3, axes, barycentre and TDB argument. [Paper](https://ssd.jpl.nasa.gov/doc/Park.2021.AJ.DE440.pdf) | `96c3945deb12e0f0843c2bf0703d3542d950cf85ff903b1fe11a501634f68ee0` |
| JPL SSD DE440/LE440 ASCII `header.440`, GROUP 1030, GROUP 1040/1041 AU, GROUP 1050 positional triplets. [Header](https://ssd.jpl.nasa.gov/ftp/eph/planets/ascii/de440/header.440) | `0f4636b663e6f00af9efa2b605ef23635489f56b23dd1a5e3821d3acc6ac3359` |
| JPL SSD ASCII format, GROUPs 1050/1070, ordering and km. [Format](https://ssd.jpl.nasa.gov/ftp/eph/planets/ascii/ascii_format.txt) | `ee3c94fcb66eb15efa6fd0084e1629c8464defafa547d73c641eb692a7bb73dd` |
| JPL SSD reference reader `testeph.f`, routines INTERP and STATE, normalized argument, endpoint rule and AU output. [Reader](https://ssd.jpl.nasa.gov/ftp/eph/planets/fortran/testeph.f) | `18f32f073c1a345850d9deebc8b53b06c83a386c066b566f65001b51adeb7120` |
| DE440 ASCII block, record 980. [Block](https://ssd.jpl.nasa.gov/ftp/eph/planets/ascii/de440/ascp01550.440) | `ed95a8eb19f2c833dfb118691956623d7a576db6b77513e599d604d79edb6375` |
| DE440 comparison output, Mercury row at JD 2318535.5. [Reference](https://ssd.jpl.nasa.gov/ftp/eph/planets/ascii/de440/testpo.440) | `45084a7f406b8e41032e7d99dd8042d4df97a9f752a68c06d1a27af16693429f` |
