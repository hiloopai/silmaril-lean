"""Check decimal overlap and radix differences on unchanged UTF-8 source."""

from pathlib import Path
import sys


def run(name, error=None, message=None, events=None):
    path = Path(sys.argv[1]) / f"{name}.star"
    values = {}
    try:
        exec(compile(path.read_bytes(), path, "exec"), values)
    except Exception as fault:
        assert type(fault) is error and message in str(fault), (name, type(fault), str(fault))
        assert "out" not in values
        print(f"{name}: {type(fault).__name__}: {fault}")
    else:
        assert error is None, name
    if events is not None:
        assert values["events"] == events, (name, values["events"])
    return values


shared = run("shared", events=[1, 2, 3, 4])
for name, want in {
    "zero": "0|0",
    "tiny": "0|0|0|0",
    "fractions": "3|-3|0|0|1|-1",
    "edge": "9223372036854774784|9223372036854775808|-9223372036854775808|-9223372036854777856",
    "wide": "18446744073709551616|-18446744073709551616",
    "largest": str(((1 << 53) - 1) << 971),
    "named": "-2",
    "at_cap": "a" * 65532 + "1234",
}.items():
    assert shared[name] == want, name
print("decimal results, operand effects and 65536-byte cap control matched")
assert run("oversized", events=[1, 2])["out"] == "a" * 65533 + "1234"
print("CPython produced the 65537-byte result")

run("radix", TypeError, "%o format: an integer is required", [1, 2])
for name, error, message in [
    ("infinity_d", OverflowError, "cannot convert float infinity to integer"),
    ("nan_i", ValueError, "cannot convert float NaN to integer"),
    ("negative_infinity_o", TypeError, "%o format: an integer is required"),
    ("nan_x", TypeError, "%x format: an integer is required"),
    ("infinity_X", TypeError, "%X format: an integer is required"),
    ("named_nan", ValueError, "cannot convert float NaN to integer"),
    ("missing_name", KeyError, "x"),
    ("earlier_unknown", ValueError, "unsupported format character"),
    ("nan_before_extra", ValueError, "cannot convert float NaN to integer"),
    ("late_infinity", OverflowError, "cannot convert float infinity to integer"),
]:
    run(name, error, message, [1, 2])
