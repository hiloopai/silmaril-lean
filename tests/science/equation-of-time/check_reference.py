"""Reproduce the NOAA fractional-year fixtures using the Python standard library."""

import calendar
import csv
from datetime import date
import math
from pathlib import Path


def main():
    count = 0
    fixture = Path(__file__).with_name("reference.csv")
    with fixture.open(newline="") as stream:
        for row in csv.DictReader(stream):
            day = date.fromisoformat(row["date"])
            hour = float(row["hour"])
            ordinal = day.timetuple().tm_yday
            year_days = 366 if calendar.isleap(day.year) else 365
            case = f"{day} at hour {hour}"
            if ordinal != int(row["day_of_year"]) or year_days != int(row["days_in_year"]):
                raise ValueError(f"{case} has inconsistent calendar fields")
            if not 0 <= hour < 24:
                raise ValueError(f"{case} has an invalid hour")

            gamma = (2 * math.pi / year_days) * (ordinal - 1 + (hour - 12) / 24)
            series = (
                0.000075
                + 0.001868 * math.cos(gamma)
                - 0.032077 * math.sin(gamma)
                - 0.014615 * math.cos(2 * gamma)
                - 0.040849 * math.sin(2 * gamma)
            )
            values = {
                "gamma_rad": gamma,
                "series_rad": series,
                "exact_minutes": (720 / math.pi) * series,
                "published_minutes": 229.18 * series,
            }
            for name, actual in values.items():
                expected = float(row[name])
                if not math.isclose(actual, expected, rel_tol=0, abs_tol=1e-11):
                    raise ValueError(f"{case} {name} got {actual:.17g}, expected {expected:.17g}")
            count += 1
    if not count:
        raise ValueError(f"{fixture} contained no reference cases")
    print(f"Checked {count} NOAA equation-of-time reference cases")


if __name__ == "__main__":
    main()
