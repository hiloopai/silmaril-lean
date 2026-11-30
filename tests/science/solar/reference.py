#!/usr/bin/env python3
"""Reproduce reference.csv using Python's standard library and pinned ERFA."""
import argparse
import csv
import ctypes
import io
import math
from pathlib import Path
from typing import NamedTuple, Tuple

J2000 = 2451545.0
AU_METRES = 149597870700
LIGHT_AU_PER_DAY = 299792458 * 86400 / AU_METRES
ARCSEC = math.pi / 648000
CASES = (
    # TT days and TT-UT1 seconds for synthetic co-observation pairs.
    # Site longitude is east-positive.
    ("j2000", 0.0, 63.8, 51.48, 0.0),
    ("perihelion", 8404.625, 69.2, 40.713, -74.006),
    ("march_before_zero", 8479.375, 69.2, 0.0, 0.0),
    ("march_after_zero", 8479.5, 69.2, 0.0, 0.0),
    ("june_solstice", 8572.125, 69.2, 66.56, 25.7),
    ("aphelion", 8586.75, 69.2, -33.87, 151.21),
    ("september_before_wrap", 8665.75, 69.2, 35.68, 139.69),
    ("september_after_wrap", 8665.875, 69.2, 35.68, 139.69),
    ("december_solstice", 8755.875, 69.2, -23.44, -45.0),
    ("near_zenith", 0.0, 63.8, -23.03, 0.82),
    ("southern_high_latitude", 18262.375, 70.0, -85.0, 170.0),
    ("early_epoch", -36001.25, 0.0, 20.0, -160.0),
    ("late_epoch", 36001.25, 75.0, 62.0, 145.0),
)

Vec = ctypes.c_double * 3
Matrix = Vec * 3
PV = Vec * 2
DoublePtr = ctypes.POINTER(ctypes.c_double)
D = ctypes.c_double
Direction = Tuple[float, float, float]


class Evaluation(NamedTuple):
    radius: float
    geometric_long: float
    correction: float
    ecliptic: Direction
    equatorial: Direction
    enu: Direction
    gmst: float
    ra: float
    dec: float
    hour: float
    alt: float
    az: float


def erfa_library(path):
    lib = ctypes.CDLL(str(path.resolve()))
    signatures = (
        ("Dtdb", D, (D, D, D, D, D, D)),
        ("Epv00", ctypes.c_int, (D, D, PV, PV)),
        ("Ab", None, (Vec, Vec, D, D, Vec)),
        ("Ecm06", None, (D, D, Matrix)),
        ("Pmat06", None, (D, D, Matrix)),
        ("Gmst06", D, (D, D, D, D)),
        ("Hd2ae", None, (D, D, D, DoublePtr, DoublePtr)),
    )
    for name, result, parameters in signatures:
        function = getattr(lib, "era" + name)
        function.restype = result
        function.argtypes = parameters
    return lib


def phase(y, x):
    return math.atan2(y, x) if x != 0 or y != 0 else None


def enu_from_angles(az, alt):
    return (math.cos(alt) * math.sin(az), math.cos(alt) * math.cos(az), math.sin(alt))


def transform(matrix, vector):
    return tuple(math.fsum(a * b for a, b in zip(row, vector)) for row in matrix)


def model(tt, ut1, phi, lon):
    # Binary64 transcription of Solar.Defs. Lean's real-valued model is noncomputable.
    t = tt / 36525
    mean_long = 280.46646 + t * (36000.76983 + 0.0003032 * t)
    anomaly = 357.52911 + t * (35999.05029 - 0.0001537 * t)
    m = math.radians(anomaly)
    centre = ((1.914602 - t * (0.004817 + 0.000014 * t)) * math.sin(m)
              + (0.019993 - 0.000101 * t) * math.sin(2 * m) + 0.000289 * math.sin(3 * m))
    ecc = 0.016708634 - t * (0.000042037 + 0.0000001267 * t)
    radius = 1.000001018 * (1 - ecc**2) / (1 + ecc * math.cos(math.radians(anomaly + centre)))
    geometric_long = math.radians(mean_long + centre)
    correction = -20.4898 * ARCSEC / radius
    corrected_long = geometric_long + correction
    eps = ARCSEC * (84381.406 + t * (-46.836769 + t * (-0.0001831 + t *
                    (0.00200340 + t * (-0.000000576 - 0.0000000434 * t)))))
    gmst = math.tau * (0.7790572732640 + 1.00273781191135448 * ut1) + ARCSEC * (
        0.014506 + t * (4612.156534 + t * (1.3915817 + t *
        (-0.00000044 + t * (-0.000029956 - 0.0000000368 * t)))))
    ecliptic = (math.cos(corrected_long), math.sin(corrected_long), 0.0)
    x, q, _ = ecliptic
    y, z = q * math.cos(eps), q * math.sin(eps)
    equatorial = (x, y, z)
    ra, dec = phase(y, x), phase(z, math.hypot(x, y))
    sidereal = gmst + lon
    meridian = math.cos(sidereal) * x + math.sin(sidereal) * y
    east = math.cos(sidereal) * y - math.sin(sidereal) * x
    north = math.cos(phi) * z - math.sin(phi) * meridian
    up = math.sin(phi) * z + math.cos(phi) * meridian
    enu = (east, north, up)
    return Evaluation(radius, geometric_long, correction, ecliptic, equatorial, enu, gmst,
                      ra, dec, phase(-east, meridian), phase(up, math.hypot(east, north)),
                      phase(east, north))


def reference(erfa, tt, ut1, phi, lon):
    # At the geocentre, dtdb has no topocentric term. One evaluation at TT
    # supplies TDB-TT to the precision needed for this comparison.
    tdb = tt + erfa.eraDtdb(J2000, tt, 0.0, 0.0, 0.0, 0.0) / 86400
    helio, bary = PV(), PV()
    status = erfa.eraEpv00(J2000, tdb, helio, bary)
    if status:
        raise ValueError(f"ERFA epv00 range warning at TT days {tt}")
    radius = math.hypot(*helio[0])
    geometric = Vec(*(-x / radius for x in helio[0]))
    velocity = Vec(*(x / LIGHT_AU_PER_DAY for x in bary[1]))
    aberrated = Vec()
    erfa.eraAb(geometric, velocity, radius, math.sqrt(1 - math.hypot(*velocity)**2), aberrated)

    # ERFA's mean date frame matrices include frame bias; no nutation here.
    ecm, pmat = Matrix(), Matrix()
    erfa.eraEcm06(J2000, tt, ecm)
    erfa.eraPmat06(J2000, tt, pmat)
    eg, ecliptic = transform(ecm, geometric), transform(ecm, aberrated)
    geometric_long = phase(eg[1], eg[0])
    correction = math.remainder(phase(ecliptic[1], ecliptic[0]) - geometric_long, math.tau)
    equatorial = transform(pmat, aberrated)
    x, y, z = equatorial
    ra, dec = phase(y, x), phase(z, math.hypot(x, y))
    gmst = erfa.eraGmst06(J2000, ut1, J2000, tt)
    hour = math.remainder(gmst + lon - ra, math.tau)
    az, alt = D(), D()
    erfa.eraHd2ae(hour, dec, phi, ctypes.byref(az), ctypes.byref(alt))
    return Evaluation(radius, geometric_long, correction, ecliptic, equatorial,
                      enu_from_angles(az.value, alt.value), gmst, ra, dec, hour, alt.value, az.value)


def direction_separation(a, b):
    # atan2(cross norm, dot) stays accurate even for small separations.
    x, y, z = a
    u, v, w = b
    return math.atan2(math.hypot(y * w - z * v, z * u - x * w, x * v - y * u),
                      math.fsum((x * u, y * v, z * w))) / ARCSEC


def angular_residual(a, b):
    return math.remainder(a - b, math.tau) / ARCSEC


def records(erfa):
    for name, tt, delta_t, lat, lon in CASES:
        ut1 = tt - delta_t / 86400
        m = model(tt, ut1, math.radians(lat), math.radians(lon))
        r = reference(erfa, tt, ut1, math.radians(lat), math.radians(lon))
        residuals = (
            angular_residual(m.geometric_long, r.geometric_long),
            m.correction / ARCSEC, r.correction / ARCSEC,
            direction_separation(m.ecliptic, r.ecliptic),
            direction_separation(m.equatorial, r.equatorial),
            direction_separation(m.enu, r.enu),
            angular_residual(m.gmst, r.gmst),
            angular_residual(m.ra, r.ra),
            angular_residual(m.dec, r.dec),
            angular_residual(m.hour, r.hour),
            angular_residual(m.alt, r.alt),
            angular_residual(m.az, r.az),
        )
        yield (name, tt, delta_t, lat, lon, f"{m.radius:.9f}", f"{r.radius:.9f}",
               *(f"{x:.5f}" for x in residuals))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("erfa_so", type=Path)
    parser.add_argument("--check", action="store_true", help="compare with the checked-in fixture")
    args = parser.parse_args()
    output = io.StringIO()
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(("case", "tt_days", "tt_minus_ut1_seconds", "latitude_deg", "longitude_east_deg",
                     "model_radius_au", "erfa_radius_au", "geometric_lon_residual_arcsec",
                     "model_aberration_lon_arcsec", "erfa_aberration_lon_arcsec",
                     "ecliptic_separation_arcsec", "equatorial_separation_arcsec", "enu_separation_arcsec",
                     "gmst_residual_arcsec", "ra_residual_arcsec", "dec_residual_arcsec",
                     "hour_residual_arcsec", "alt_residual_arcsec", "az_residual_arcsec"))
    writer.writerows(records(erfa_library(args.erfa_so)))
    if args.check:
        expected = list(csv.reader(Path(__file__).with_name("reference.csv").read_text().splitlines()))
        observed = list(csv.reader(output.getvalue().splitlines()))
        if len(observed) != len(expected) or observed[0] != expected[0]:
            raise SystemExit("reference.csv shape changed")
        for actual, golden in zip(observed[1:], expected[1:]):
            if len(actual) != len(golden) or actual[:5] != golden[:5] or any(
                not math.isclose(float(a), float(b), rel_tol=0, abs_tol=tolerance)
                for a, b, tolerance in zip(actual[5:], golden[5:], (2e-9, 2e-9) + (2e-4,) * 12)
            ):
                raise SystemExit(f"reference.csv differs in case {actual[0]}")
        print(f"{len(observed) - 1} reference cases reproduced")
    else:
        print(output.getvalue(), end="")


if __name__ == "__main__":
    main()
