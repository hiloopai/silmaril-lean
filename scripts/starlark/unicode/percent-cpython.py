"""Observe CPython on the unchanged percent-format fixtures it can run."""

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
    "single": "é",
    "multiple": "a=雪 n=-10 i=12 o=-11 x=-ff X=FF % None",
    "big": "10000000000000000",
    "empty": "%",
    "scalar": "True",
    "mapped": "雪 4 雪",
    "unused_map": "%",
    "num": 2,
    "float_mod": True,
    "at_cap": "aa'" + r"\u200b" * 10922 + "'",
}.items():
    assert shared[name] == want, name
print("shared results and operand order match")

assert run("quotes")["out"] == "'é'"
print("repr uses single quotes in this CPython control")

for name, want in [
    ("width", "007"),
    ("flags", "+7"),
    ("integer_bool", "1"),
    ("char_conversion", "A"),
    ("float_conversion", "2.000000"),
    ("aggregate", "(1, 2)"),
    ("oversize", "'" + r"\u200b" * 10923 + "'"),
]:
    assert run(name, events=[1, 2])["out"] == want, name
    print(f"{name}: CPython returned the expected result")

for name, error, text in [
    ("empty_old", ValueError, "incomplete format"),
    ("incomplete", ValueError, "incomplete format"),
    ("unknown_missing", TypeError, "not enough arguments"),
    ("unknown", ValueError, "unsupported format character"),
    ("literal_extra", TypeError, "not all arguments converted"),
    ("tuple_extra", TypeError, "not all arguments converted"),
    ("incomplete_key", TypeError, "format requires a mapping"),
    ("mapping_type", TypeError, "format requires a mapping"),
    ("missing_key", KeyError, "x"),
    ("key_without_conversion", ValueError, "incomplete format"),
    ("mapping_advances", TypeError, "not enough arguments"),
    ("late_unknown", ValueError, "unsupported format character"),
]:
    run(name, error, text, [1, 2])

run("mapped_percent", ValueError, "unsupported format character")
run("left_fault", TypeError, "not enough arguments", [1])
