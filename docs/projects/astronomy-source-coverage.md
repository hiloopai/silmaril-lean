# Astronomy source coverage

The table profiles in `Silmaril.Science.Astronomy.Ephemeris.Tables` describe
selected printed quantities. A checked date projection uses
`Numeric.Gregorian.CivilDate.toEpochDay?` and `Numeric.DayIndex.weekday`.
This identifies the civil date sharing the printed noon's date label.
The solar hour origin and meridian remain properties of the edition.
Astronomy Foundation and Logic Ephemeris consume Cartesian positions on
specified time axes. These rows supply angles and source-local time
arguments, so the adapter stops at the date label.

## Dated profiles

| Profile and coverage | Verified source convention | Lean scope |
| --- | --- | --- |
| **1767 British almanac**, January p. 2 | Greenwich apparent noon, on a noon-to-noon astronomical day. RA in h/m/s of time, south declination in degrees/minutes/arcseconds, equation of time in time min/s added to apparent time, and its adjacent-day difference in time seconds. The page also prints zodiacal solar longitude. The Explanation gives proportional change from the preceding Greenwich apparent noon and explicitly uses the daily differences for the equation of time. | Models date and weekday, RA, south declination and the additive correction. An interpolation interval requires consecutive January labels and a printed difference agreeing with the endpoints. Its fractional argument is apparent hours since the earlier noon divided by 24. Jan. 1 and 2 give 247 and 275 time seconds, and the printed difference of 28 gives 261 at half an apparent day. |
| **1912 American ephemeris**, first edition, January p. 3 (table II) | Greenwich **mean** noon, on a noon-based astronomical day. The Sun's **apparent** RA and Dec include aberration and nutation. RA is in h/m/s of time to 0.01 s, south Dec to 0.1″. Hourly differences are time seconds to 0.001 s for RA and the equation of time, and angular seconds to 0.01″ for Dec. The correction, to 0.01 s of time, is subtracted from mean time. Sidereal time of mean noon is tabulated as the mean Sun's RA. The manual describes using hourly differences and interpolating those differences halfway to the requested hour for finer work. | Models the table II columns and a Jan. 1 witness. January 32 stays a printed label and the literal Gregorian projection returns `none`. Table I on p. 2, at Greenwich apparent noon with a distinct correction column, is a verified comparison. Its schema and both pages' hourly reduction algorithms are open. |

The historical RA conversion is exact at 15 arcseconds per second of RA
time. The south sign applies to the entire declination magnitude. These
units preserve the meaning of the printed columns without specifying a
modern equinox, axes realization, range or observer correction model.
The 1767 reduction and equinox were unverified. The 1912 manual verifies
the named apparent-place corrections and leaves a modern frame bridge open.
A projection to a civil label gives no UT1, UTC or TT instant. The noon
boundary also means that an astronomical hour after midnight can have the
following civil day's date, as the edition instructions illustrate.

The 1767 bound transfers supplied endpoint errors to the interpolant of
the comparison endpoints on the same apparent-hour fraction. It gives
`(1 − u) * e₀ + u * e₁` for `0 ≤ u ≤ 1`. At the midpoint the test
uses endpoint errors of 1/4 s and 1/2 s and checks the resulting 3/8 s
bound. Any display-quantization assumption belongs in the endpoint data.
Interpolation remainder against a continuous reference, computation
roundoff and physical ephemeris error are separate. The 1767 Explanation
p. 151 discusses the calculation's limitations and a planned change for
1768, so even adjacent editions require their own convention check.

### Historical source pins

Each digest is SHA-256 of the linked image response. Cambridge URLs
specify the derivative size. The American title leaf says 1912, first
edition, Washington GPO 1909. The archive item's collection metadata
gives 1855 and is unsuitable as an edition identifier.

| Edition and locator | Image hash | Source |
| --- | --- | --- |
| Maskelyne and Commissioners of Longitude, *Nautical Almanac and Astronomical Ephemeris for 1767*, London imprint 1766, January p. 2 | `8e7ebd206fa0dc93402fec0509d788781fe70347514a4ddd688769a8b28db19c` | [Cambridge/National Maritime Museum NAO1767](https://images.lib.cam.ac.uk/iiif/PR-NAO-01767-000-00016.jp2/full/950,/0/default.jpg) |
| 1767 Explanation, opening p. [145], meridian and noon convention | `aa42960672dfa9c302eb99ce4c5490f065e5cfceeb6423f5067ce7c98733de78` | [Opening page](https://images.lib.cam.ac.uk/iiif/PR-NAO-01767-000-00159.jp2/full/800,/0/default.jpg) |
| 1767 Explanation, p. 148, proportion according to daily change | `f9772c2f504ebb02533b289d12c02ab6e9f471c8ed9944ccfee906d6c1ce3c4f` | [p. 148](https://images.lib.cam.ac.uk/iiif/PR-NAO-01767-000-00162.jp2/full/800,/0/default.jpg) |
| 1767 Explanation, pp. 150–151, daily equation differences and limits | `8b514c48d7cf200d8ea7abcc01a59bcf75167f64f0eba7210960d3635474cfaf` (150), `7ce47cea5f78b3904d674856538ddce5600d788b0298369f20f4bb30cfe3159d` (151) | [p. 150](https://images.lib.cam.ac.uk/iiif/PR-NAO-01767-000-00164.jp2/full/800,/0/default.jpg) · [p. 151](https://images.lib.cam.ac.uk/iiif/PR-NAO-01767-000-00165.jp2/full/800,/0/default.jpg) |
| USNO *American Ephemeris and Nautical Almanac for 1912*, January p. 3 | `520bcaa28e3f8eac5d8ebb804b2d2254f8a159eb838604b7d4739afb69d1652d` | [New York Public Library copy, Archive n25](https://archive.org/download/americanephemer02offigoog/page/n25/mode/1up) · [Title leaf](https://archive.org/details/americanephemer02offigoog/page/n7/mode/1up) |
| 1912 January p. 2 (table I), comparison page | `6d58b03c1e0f471c1e3b29cf52b5d1069e0a239c59f0c2fd9e5f91b8f626542a` | [Archive n24](https://archive.org/download/americanephemer02offigoog/page/n24/mode/1up) |
| 1912, “Astronomical Day”, p. 686 | `85a191721653ba80931ea2987dd090fa36e590342966c6c8dc99e9519abacac5` | [Archive n708](https://archive.org/download/americanephemer02offigoog/page/n708/mode/1up) |
| 1912, “Use of the Tables”, pp. 688–689, table II | `c420a9a886f3773f0ab48b9dc94be18fbc2bbf7e891ed2f04e35ea48b5a3b07a` (688), `14849ba28d99b828217f2e6eb5202ee1ef98418fa4e44e9f0fa3ef7e033e256d` (689) | [p. 688](https://archive.org/download/americanephemer02offigoog/page/n710/mode/1up) · [p. 689](https://archive.org/download/americanephemer02offigoog/page/n711/mode/1up) |

## Coverage across source families

**Status snapshot, 2026-11-30.** The guarded Keplerian chart and both historical
profiles are on main. The modified equinoctial chart is in this change. The
DE440 and FK4/FK5 changes are ready for review independently. “Verified source”
marks an inspected specification, page or archive artifact.
[Keplerian #5599](https://github.com/hiloopai/silmaril-lean/pull/5599) ·
[Historical tables #5615](https://github.com/hiloopai/silmaril-lean/pull/5615)

| Family | Verified source and source contract | Lean status and limits |
| --- | --- | --- |
| Classical Keplerian osculating ellipse | The MIT lecture gives the two-body radius and velocity relations. NAIF specifies central GM, a same-epoch inertial state and the circular/equatorial degeneracies. The classical chart uses `a,e,i,Ω,ω,ν`, with epoch, axes, centre and units supplied separately. [MIT 16.346 Lecture 2, PDF pp. 2 and 5](https://ocw.mit.edu/courses/16-346-astrodynamics-fall-2008/dbce406df8d13e052f9229880ed96c02_lec_02.pdf) · [NAIF oscelt_c 1.0.3, inputs and exceptions](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/oscelt_c.html) | Implemented in `Orbit.Keplerian` on main. Guarded forward map in fixed ICRS-oriented axes, use of TDB, km and km/s, whole-turn law and angular-momentum witness. The partial inverse, open conics and anomaly propagation are open. |
| Other conic charts and mean elements | Walker eq. (2) and §3 specify the true-longitude chart, the positive radius factor and the excluded inclination π. The 1986 erratum corrects differential equations and leaves these snapshot conventions intact. Broucke–Cefola supplies a separate equinoctial source. NAIF's distinct rate-based equinoctial profile has mean longitude and pole parameters and rejects `e > 0.9`. Cartesian states have their own degeneracies for inverse extraction. CCSDS separates the OPM osculating block, OEM state records and OMM mean theory. TLE/SGP4 is a theory-specific mean-element family with TEME output. [Broucke–Cefola, 1972, pp. 303–310](https://ntrs.nasa.gov/citations/19720051438) · [Walker et al., 1985, pp. 409–419](https://doi.org/10.1007/BF01227493) · [1986 erratum](https://doi.org/10.1007/BF01238929) · [NAIF eqncpv_c 1.0.1](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/cspice/eqncpv_c.html) · [CCSDS 502.0-B-3, Tables 3-2/3-3 and 4-2/4-3, §5](https://ccsds.org/Pubs/502x0b3e1.pdf) | This change implements `Orbit.ModifiedEquinoctial`, with positive semilatus rectum and radius factor, a whole-turn law, full forward-state overlap on regular classical ellipses and an exact circular/equatorial witness. The chart excludes the opposite pole and uses the physical radius branch of open conics. The state inverse, retrograde chart, propagation, Delaunay, Poincaré and rotation-parameter profiles are open. A mean-element conversion requires its named theory. |
| Historical and later annual almanacs | The 1961 joint supplement §1B documents the 1834 mean-time, 1925 day-boundary and 1960 ephemeris-time transitions. *Connaissance des Temps* 2025 pp. xv–xix describes daily TT solar, six-hour TT lunar, separate UT1 tables, and a lunar interpolation example using the Bessel stencil. [1961 Supplement, 1974 reprint](https://archive.org/details/astronomicalalmanac1961) · [IMCCE 2025, pp. xv–xix and lunar p. 36](https://www.imcce.fr/content/medias/publications/publications-institutionnelles/connaissance-temps/2025.pdf#page=17) | The two January profiles above are implemented on main. Original 1834, 1925 and 1960 annual pages, earlier French and 1855 US issues, the 1954 *Improved Lunar Ephemeris* and the 2025 cubic Bessel stencil are open. The 1961 supplement verifies transitions without establishing the full schemas of the original issues. |
| Fundamental ephemerides | DE440 ASCII groups 1030/1050/1070 encode JED coverage `2287184.5–2688976.5`, release-specific coefficient series and 32-day records with subintervals. Park et al. gives TDB and ICRF3 alignment. Cartesian position coefficients in km distinguish the Earth–Moon barycentre, geocentric Moon and other series. INPOP19A supplies separately labelled TDB and TCB products with optional time differences. SPK type 2 stores position coefficients and type 3 stores position and velocity. [Park et al. 2021, §§2.1–2.3](https://ssd.jpl.nasa.gov/doc/Park.2021.AJ.DE440.pdf) · [DE440 header](https://ssd.jpl.nasa.gov/ftp/eph/planets/ascii/de440/header.440) · [JPL ASCII format](https://ssd.jpl.nasa.gov/ftp/eph/planets/ascii/ascii_format.txt) · [INPOP19A, 2019-12-16 README](https://ftp.imcce.fr/pub/ephem/planets/inpop19a/README.txt) · [NAIF SPK data types](https://naif.jpl.nasa.gov/pub/naif/toolkit_docs/C/req/spk.html) | DE440 positional evaluation is ready for review in [#5631](https://github.com/hiloopai/silmaril-lean/pull/5631). The PR checks a release-specific layout, exact Chebyshev evaluation and a partial Foundation position bridge. One Mercury component in record 980 at JED 2318535.5 was compared externally by exact arithmetic with `testpo.440`. Velocity, barycentre reconstruction and historical ET or barycentric scale conversion remain open. Other ASCII formats, kernel coverage and observer tables require their own profiles. |
| FK4, FK5 and supplements | CDS I/143 documents the FK4 B1950 catalogue, other printed epochs/equinoxes and the distinct FK4 Supplement. I/149A and I/175 document Basic FK5 and the Extension, with J2000 and B1950 renderings in the FK5 system. RA proper motion uses seconds of time per tropical century in FK4 and per Julian century in FK5. The systems, equinoxes, catalogue epochs and two mean observing epochs are separate. SOFA specifies E-terms, precession and proper-motion conventions for its standard-epoch transform. [FK4/FK4S 1963, ARI nos. 10–11, I/143 byte tables](https://vizier.cfa.harvard.edu/ftp/cats/I/143/ReadMe) · [Basic FK5 1988, ARI no. 32, I/149A](https://vizier.cfa.harvard.edu/ftp/cats/I/149A/ReadMe) · [FK5 Extension 1991, ARI no. 33, I/175](https://vizier.cfa.harvard.edu/ftp/cats/I/175/ReadMe) · [SOFA C 2023-10-11, fk425/fk524](https://www.iausofa.org/2023-10-11c) | Decoded FK4 and Basic FK5 fields, exact angular normalization and a comparison of common entry 1 are ready for review in [#5651](https://github.com/hiloopai/silmaril-lean/pull/5651). Supplement and extension layouts are documented. The transformation, pole treatment, missing-field policy, catalogue-specific corrections and original printed provenance need separate work. |

For the external DE440 comparison, the header digest is
`0f4636b663e6f00af9efa2b605ef23635489f56b23dd1a5e3821d3acc6ac3359`,
the ASCII block digest is
`ed95a8eb19f2c833dfb118691956623d7a576db6b77513e599d604d79edb6375`,
and the reference table digest is
`45084a7f406b8e41032e7d99dd8042d4df97a9f752a68c06d1a27af16693429f`.
These bytes identify a comparison between release products.
[ASCII block](https://ssd.jpl.nasa.gov/ftp/eph/planets/ascii/de440/ascp01550.440) ·
[Reference table](https://ssd.jpl.nasa.gov/ftp/eph/planets/ascii/de440/testpo.440)

## Catalogue expansion and rights

Add editions by printed table and observable, with the edition's date
label, day origin, meridian, axes or reduction, unit, display increment,
supported interpolation and artifact hash. A useful next historical
comparison is the 1767 lunar-distance page or 1912 table I, followed by a
distinct Bessel interpolation profile from the 2025 French issue. Keep
phenomena as event records. The 1767 zodiacal longitude column and lunar-angle tables
have different encodings from the solar RA column. Treat corrections to
other editions as their own records. [1767 lunar distances, January p. 9](https://images.lib.cam.ac.uk/iiif/PR-NAO-01767-000-00023.jp2/full/950,/0/default.jpg) · [1912 table I, January p. 2](https://archive.org/details/americanephemer02offigoog/page/n24/mode/1up)

Use citations and small factual transcriptions. Cambridge's manifest
distinguishes image uses, and the archive scan and the underlying historical
publication have separate provenance. Affirmative bulk repackaging terms
for the JPL ASCII product and the CDS catalogue payloads were unverified.
NAIF's redistribution rules address its distributed kernels. IMCCE gives
terms for attributed illustrative examples and a separate reproduction
procedure. [Cambridge manifest](https://cudl.lib.cam.ac.uk/iiif/PR-NAO-01767) ·
[NAIF rules](https://naif.jpl.nasa.gov/naif/rules.html) ·
[IMCCE terms](https://www.imcce.fr/mentions-legales)
