# FK4 and FK5 fundamental-star catalogue schemas

The Lean headers in `Silmaril/Science/Astronomy/Catalogue/Fundamental` model
decoded astrometric fields from the CDS machine distributions of FK4 B1950
and Basic FK5. They retain the reference system, equinox of the coordinate
axes, standard catalogue epoch of the place and motion, and two separate mean
observing epoch fields. The equinox and catalogue epoch are typed labels.
The observing epochs are exact decimal year offsets from 1900 as printed.
The column documentation does not specify a physical time scale for those
offsets, so they stay distinct from instants in Astronomy.Foundation.

## Source pins

Hashes are SHA-256 of the archived bytes. The CDS layouts describe later
machine editions. I/143 “Historical Notes” records JPL corrections,
reformatting and added parallaxes. I/149A and I/175 “History” record ADC
format changes. The original printed rows and page layouts were unverified.

| Publication and archive locator | SHA-256 |
| --- | --- |
| Fricke & Kopff (1963), ARI no. 10 (FK4) and no. 11 (Supplement), CDS I/143 standardized [ReadMe, 24 July 1997](https://vizier.cfa.harvard.edu/ftp/cats/I/143/ReadMe) | `9f0cb7870d7c80f01bfd092159ac8011ad561c76891616818483f988d8a042f5` |
| I/143 [earlier machine description, Data Files and §2](https://vizier.cfa.harvard.edu/ftp/cats/I/143/fk4_desc.txt) | `b117a10c76fddbdb4d825908cf326da8d7f6ffcb4179aab04c67e1838f4fd66b` |
| I/143 [`fk4_1950.dat`](https://vizier.cfa.harvard.edu/ftp/cats/I/143/fk4_1950.dat) | `de430f1f4062fad61919b3d430714831d0423a64e1779090bdd810bd4602f852` |
| I/143 [`fk4_supp.dat`](https://vizier.cfa.harvard.edu/ftp/cats/I/143/fk4_supp.dat) | `ad30d1fda89ff8c4d659030ef8cc399176a4bf6858ef3ceba06b47b8aa82bdfc` |
| Fricke, Schwan, Lederle et al. (1988), ARI no. 32 (Basic FK5), CDS I/149A [ReadMe](https://vizier.cfa.harvard.edu/ftp/cats/I/149A/ReadMe) | `9b35679eb2bc623538baecbb1a4f94d1e7522c58928feaf8509a34b6ce59f7d8` |
| I/149A [`catalog.gz`](https://vizier.cfa.harvard.edu/ftp/cats/I/149A/catalog.gz), compressed | `67a228e2adacdb559ea5ec8305ca84d1d81f278af70483aac46beacd8e308a13` |
| W. H. Warren Jr. (January 1990), NSSDC/WDC-A-R&S 90-01, [Basic FK5 machine documentation](https://ntrs.nasa.gov/api/citations/19910021720/downloads/19910021720.pdf#page=15), §2.2 Table 2, “Proper motions” (printed p. 5, PDF p. 15) | `d9253dc529c9650c78c98ac7cedff81dc05c4030d218e6a2f6364faf49d0df5e` |
| Fricke, Schwan, Corbin et al. (1991), ARI no. 33 (FK5 Extension), CDS I/175 [ReadMe](https://vizier.cfa.harvard.edu/ftp/cats/I/175/ReadMe) | `20784703890fa2eb91e81bbb854cfec04498f339c4ad5803620dd404cb8249bc` |
| I/175 [`fk5e.dat.gz`](https://vizier.cfa.harvard.edu/ftp/cats/I/175/fk5e.dat.gz), compressed | `23feb0e533102214e0449289811decb6ba7a08c48a94e105426a1bfb776186e1` |
| IAU SOFA C [issue 2023-10-11](https://www.iausofa.org/2023-10-11c), [compressed source archive](https://www.iausofa.org/s/sofa_c-20231011tar.gz) | `d9c10833cae8b4d9361a0ffda31ec361fd1262362025bec4d4e51a880150ace2` |

## Profiles and columns

Byte ranges below are one-based and inclusive in the CDS ReadMe
“Byte-by-byte” tables, with widths measured before the line ending.

| Profile | Coordinates, motions and other fields |
| --- | --- |
| **FK4 B1950, implemented astrometric fields.** I/143 `fk4_1950.dat`, 1,535 × 186 bytes. | FK4 number 1–4, RA 28–39 and Dec 97–109 in FK4 at B1950 equinox and epoch. RA/Dec proper motions 61–68 and 129–135 in RA seconds of time and Dec arcseconds per tropical century. Position variations `Cvar` 41–49 and 111–118 are per tropical century. Half secular variations `Svar` 51–59 and 120–127 and proper-motion variations 70–76 and 137–141 are per tropical century squared. RA/Dec observing epochs 78–82 and 143–147. Position errors at the mean epochs 84–89 and 149–153 in RA seconds of time and Dec arcseconds. Motion errors 91–95 and 155–158 in the corresponding motion units. Optional parallax in arcseconds 182–186. The file has no radial-velocity column. |
| **Basic FK5, implemented astrometric fields.** I/149A `catalog.gz`, 1,535 × 190 bytes decoded. | FK5 number 1–4. J2000 RA/Dec and motion 6–46. The B1950 block 48–88 uses B1950 equinox and epoch within FK5. ReadMe “Note on RAs, RA1950s, DEs, DE1950s” describes derivation from the J2000 block using IAU 1976 conventions with elliptic aberration terms removed. Both motion blocks use RA seconds of time and Dec arcseconds per Julian century, as specified in NSSDC §2.2 Table 2. Observing epochs 90–94 and 107–111. RA position and motion errors 96–99 and 101–105 are in milliseconds of RA time, with the latter per Julian century. Dec errors 113–116 and 118–122 are in centiarcseconds (10 mas), with the latter per Julian century. Optional parallax 139–144 in arcseconds and radial velocity 147–152 in km/s. |
| **FK4 Supplement, descriptor only.** I/143 `fk4_supp.dat`, 1,987 × 77 bytes. | Marker 0293 at 1–4 and FK4 Supplement number 6–9. B1950 FK4 RA 29–40, Dec 51–63, tropical-century motions 42–49 and 65–71, optional parallax 73–77. Photovisual magnitude, spectral type, duplicity flag and GC identifier precede the position. The schema omits the mean observing epochs, formal errors, variation fields and radial velocity. The earlier machine description §2 uses 55-byte records. |
| **FK5 Extension, descriptor only.** I/175 `fk5e.dat.gz`, 3,117 rows, nominal width 190. | Extension IDs start at 2003 in the payload. The FK5-system J2000 and B1950 blocks 6–88 use the Basic FK5 display units. I/175 “Note on pmRA and pmDE” specifies Julian centuries for both. Mean epoch columns 90–94 and 107–111, with different RA error ranges 95–99 and 100–105. Optional parallax 139–145 and RV 147–153 have more displayed digits than Basic FK5. The pinned payload has 2,114 rows of 190 bytes and 1,003 of 183, ending before the trailing GC area. General padding rules were unverified. |

The I/143 “File Summary” assigns both equinox and catalogue epoch by file.
The B1975 file also contains 1,535 stars, and each of B1955, B1960, B1965 and
B1970 contains 52 polar stars. The common byte table labels its position
columns B1950, while the older machine description “Data Files” says the
equinox and epoch follow the file. Lean models the pinned B1950 payload.
Photometry, flags, spectra, cross-identifications, arbitrary FK epochs and
fixed-width parsing are outside the decoded records.

For Basic FK5, the ReadMe's “Note on e_RAs and e_DEs” defines position
errors at each mean observing epoch and excludes errors of the FK5 system,
equinox and equator. Lean stores these uncertainty columns separately from
positions and rates and normalizes them into seconds of RA time or arcseconds,
with the motion errors per century. The errors are descriptive catalogue
fields, with no guaranteed error interval or propagated covariance.
Optional fields preserve blanks independently of numerical zero.
The basic FK4 and FK5 shapes provide no covariance, independent joint
observing instant, or conformance check for every historical row.

## Checked comparison

RA digits normalize into a half-open turn starting at zero. At either
declination pole the lower digits are zero. Signed zero normalizes to zero.
A second of RA coordinate time spans exactly 15 arcseconds of coordinate
angle. This factor also converts RA motion without changing the century
or applying the on-sky factor `cos(δ)`. The common projection preserves
all three typed system/equinox/epoch labels. A shared `b1950` label supplies
neither a relabelling nor a transform between systems.

The first row of each of the pinned basic catalogues carries number 1
(bytes 1–4). I/149A “Note on FK5” documents the inherited numbering.
The Lean tests use factual values from those rows. I/143 `fk4_1950.dat`
bytes 28–39 give `00h 05m 47.841s`, or **5217.615″**. I/149A decoded
`catalog` bytes 6–17 give `00h 08m 23.265s`, or **7548.975″**, at J2000.
Its bytes 48–59 give `00h 05m 47.877s`, or **5218.155″**, in FK5 at B1950.
The two B1950 displays differ by exactly **0.540″** in RA coordinate angle
and **−0.16″** in declination (I/143 bytes 97–109 and I/149A bytes 69–80).
The FK5 J2000 RA motion (bytes 19–25) is `+1.039` seconds of time per
Julian century, or **+15.585″ per Julian century** in RA coordinate angle.
These exact comparisons concern the printed precision. They yield no
on-sky separation, systematic FK correction or physical accuracy bound.

## Transform and redistribution limits

SOFA `c/src/fk425.c` and `fk524.c`, “Given”, “Returned” and Notes 1–4,
cover the standard FK4 B1950 ↔ FK5 J2000 equinoxes and epochs. They require
RA and Dec in radians, coordinate derivatives in rad/tropical year for
FK4 and rad/Julian year for FK5, parallax in arcseconds, and radial velocity
in km/s positive receding. Their treatment includes an epoch and precession
change, differential elliptic aberration terms and an approximation within
10° of the poles. `fk45z.c` requires a B1950 FK4 place with its Besselian
epoch and assumes zero proper motion in FK5. The separate mean observing
epochs do not establish that input. A future adapter would need a supported
policy for absent parallax or radial velocity and a verified radial-velocity sign convention.
The schema supplies no SOFA adapter, epoch propagation, precession,
corrections or FK-to-inertial transform. The archived FK5 place at B1950
already belongs to FK5 independently of those routines.

The repository carries schema metadata and selected factual values from
one matched entry. Bulk CDS redistribution rights and the provenance of
individual fields in the original printed catalogues remain unverified.
This work uses the VizieR catalogue access tool, CDS, Strasbourg, France.
[CDS usage and attribution](https://cds.unistra.fr/vizier-org/licences_vizier.html) ·
[VizieR DOI](https://doi.org/10.26093/cds/vizier).
