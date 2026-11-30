#!/usr/bin/env python3
"""Generate or check lunar geometry cases from the pinned JPL kernel."""

import argparse
import hashlib
import json
import math
from pathlib import Path

import erfa
import numpy as np
from jplephem.spk import SPK

JD0 = 2451545.0
KERNEL_SHA256 = "c1c7feeab882263fc493a9d5a5b2ddd71b54826cdf65d8d17a76126b260a49f2"
FIXTURE = Path(__file__).with_name("de440s-cases.json")
DATES = (
    ("1950-epoch", 2433282.5),
    ("j2000", JD0),
    ("near-last-quarter", 2460402.635),
    ("near-new", 2460409.263),
    ("waxing", 2460413.0),
    ("near-first-quarter", 2460416.301),
    ("near-full", 2460424.493),
    ("waning", 2460428.0),
    ("2099-epoch", 2487704.5),
)


def low_order_moon(days_tt):
    """Numerical counterpart of Lunar.lowOrderMoon in mean ecliptic of date."""
    t = days_tt / 36525.0
    mean_longitude = math.radians(
        218.31665436 + t * (481267.88123421 + t * (-0.0015786 + t * (1 / 538841 - t / 65194000)))
    )
    d = math.radians(
        297.8501921 + t * (445267.1114034 + t * (-0.0018819 + t * (1 / 545868 + t / 113065000)))
    )
    m = math.radians(
        357.5291092 + t * (35999.0502909 + t * (-0.0001536 + t / 24490000))
    )
    p = math.radians(
        134.9633964 + t * (477198.8675055 + t * (0.0087414 + t * (1 / 69699 - t / 14712000)))
    )
    f = math.radians(
        93.2720950 + t * (483202.0175233 + t * (-0.0036539 + t * (1 / 3526000 + t / 863310000)))
    )
    e = 1 + t * (-0.002516 - 0.0000074 * t)
    lon = mean_longitude + math.radians(
        6.288774 * math.sin(p)
        + 1.274027 * math.sin(2 * d - p)
        + 0.658314 * math.sin(2 * d)
        + 0.213618 * math.sin(2 * p)
        - 0.185116 * e * math.sin(m)
        - 0.114332 * math.sin(2 * f)
    )
    lat = math.radians(
        5.128122 * math.sin(f)
        + 0.280602 * math.sin(p + f)
        + 0.277693 * math.sin(p - f)
        + 0.173237 * math.sin(2 * d - f)
    )
    r = (
        385000.560 - 20905.355 * math.cos(p)
        - 3699.111 * math.cos(2 * d - p)
        - 2955.968 * math.cos(2 * d)
        - 569.925 * math.cos(2 * p)
        + 48.888 * e * math.cos(m)
        - 3.149 * math.cos(2 * f)
    )
    return np.array([
        r * math.cos(lat) * math.cos(lon),
        r * math.cos(lat) * math.sin(lon),
        r * math.sin(lat),
    ])


def angle(a, b):
    return math.atan2(np.linalg.norm(np.cross(a, b)), np.dot(a, b))


def observe(moon, sun):
    phase = angle(-moon, sun - moon)
    return {
        "elongation_deg": round(math.degrees(angle(sun, moon)), 9),
        "phase_deg": round(math.degrees(phase), 9),
        "illuminated_fraction": round((1 + math.cos(phase)) / 2, 12),
        "longitude_sense": int(np.sign(np.cross(sun, moon)[2])),
    }


def rounded_vector(vector):
    return [round(float(component), 6) for component in vector]


def case(kernel, label, jd_tdb):
    tdb = jd_tdb - JD0
    # Zero topocentric terms give the geocentric TDB−TT offset in seconds.
    tt = tdb - erfa.dtdb(JD0, tdb, 0.0, 0.0, 0.0, 0.0) / 86400.0
    icrf_to_ecliptic = erfa.ecm06(JD0, tt)
    emb = kernel[0, 3].compute(JD0, tdb)
    emb_to_earth = kernel[3, 399].compute(JD0, tdb)
    moon = icrf_to_ecliptic @ (kernel[3, 301].compute(JD0, tdb) - emb_to_earth)
    sun = icrf_to_ecliptic @ (kernel[0, 10].compute(JD0, tdb) - emb - emb_to_earth)
    approx = low_order_moon(tt)
    return {
        "label": label,
        "jd_tdb": jd_tdb,
        "days_tt_since_2451545": round(float(tt), 12),
        "earth_to_moon_km": rounded_vector(moon),
        "earth_to_sun_km": rounded_vector(sun),
        "de440s": observe(moon, sun),
        "low_order_earth_to_moon_km": rounded_vector(approx),
        "low_order_with_de440s_sun": observe(approx, sun),
        "moon_vector_difference_km": round(float(np.linalg.norm(approx - moon)), 6),
    }


def compare(expected, actual, field):
    if isinstance(expected, dict) and isinstance(actual, dict) and expected.keys() == actual.keys():
        for key in expected:
            compare(expected[key], actual[key], f"{field}.{key}")
    elif isinstance(expected, list) and isinstance(actual, list) and len(expected) == len(actual):
        for index, (left, right) in enumerate(zip(expected, actual)):
            compare(left, right, f"{field}[{index}]")
    elif type(expected) is float and type(actual) is float:
        tolerance = 2e-6 if "_km" in field else 2e-9 if "_deg" in field else 2e-12
        if not math.isclose(expected, actual, rel_tol=0, abs_tol=tolerance):
            raise ValueError(f"{field}: expected {expected}, got {actual}")
    elif type(expected) is not type(actual) or expected != actual:
        raise ValueError(f"{field}: expected {expected!r}, got {actual!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kernel", type=Path, help="path to the pinned de440s.bsp")
    parser.add_argument("--write", action="store_true", help="rewrite the checked-in fixture")
    args = parser.parse_args()
    with args.kernel.open("rb") as source:
        digest = hashlib.file_digest(source, "sha256").hexdigest()
    if digest != KERNEL_SHA256:
        parser.error(f"unexpected DE440s SHA-256: {digest}")
    with SPK.open(str(args.kernel)) as kernel:
        data = [case(kernel, *date) for date in DATES]
    if args.write:
        FIXTURE.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    else:
        compare(json.loads(FIXTURE.read_text(encoding="utf-8")), data, "cases")
        print(f"Checked {len(data)} lunar cases against DE440s {digest}.")


if __name__ == "__main__":
    main()
