"""Check finite overlap and profile differences on unchanged UTF-8 source."""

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


shared = run("shared", events=[1, 2])
for name, want in {
    "zero": "0.000000", "negzero": "-0.000000", "fraction": "1.250000",
    "negative": "-2.875000", "tiny": "0.000000", "subnormal": "0.000000",
    "near_half": "1.000001", "ties": "0.007812|0.023438|-0.007812|-0.023438",
    "carry": "1.000000|-0.000000", "power": "100000000000000000000.000000",
    "largest": str(((1 << 53) - 1) << 971) + ".000000",
    "integer": "123456789012345677877719597056.000000", "named": "-0.125000",
    "at_cap": "a" * 65528 + "1.250000",
}.items():
    assert shared[name] == want, name
assert shared["modulo"] is True
print("CPython agrees on the finite %f controls, operand effects, and modulo")

special = run("special")
assert special["pos"] == "inf" and special["neg"] == "-inf" and special["nan_text"] == "nan"
assert special["upper"] == "1.250000|INF|-INF|NAN"
assert run("bad_type", events=[1, 2])["out"] == "1.000000"
assert run("oversized", events=[1, 2])["out"] == "1.250000" + "a" * 65529
print("CPython formats uppercase F, omits the positive infinity sign in %f, and converts bool")

run("coercion", OverflowError, "int too large to convert to float")
run("bad_string", TypeError, "must be real number", [1, 2])
run("upper_type", TypeError, "must be real number", [1, 2])
run("missing", KeyError, "x", [1, 2])
run("no_arg", TypeError, "not enough arguments", [1, 2])
run("first_field", TypeError, "must be real number", [1, 2])
run("late", TypeError, "must be real number", [1, 2])
