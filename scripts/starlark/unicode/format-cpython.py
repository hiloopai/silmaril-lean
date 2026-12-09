"""Observe CPython on unchanged UTF-8 fixtures that use common syntax."""

from pathlib import Path
import sys


def run(name, error_type=None, events=None):
    path = Path(sys.argv[1]) / f"{name}.star"
    values = {}
    try:
        exec(compile(path.read_bytes(), path, "exec"), values)
    except Exception as error:
        assert type(error) is error_type, (name, type(error), error)
        assert "out" not in values
        print(f"{name}: {type(error).__name__}: {error}")
    else:
        assert error_type is None, name
    if events is not None:
        assert values["events"] == events, (name, values["events"])
    return values


shared = run("shared", events=[1, 3, 2, 4])
assert shared["saved"] == "a雪bécTruedNone"
assert shared["manual"] == "{🙂} -23 🙂"
assert shared["scalar"] == "None True -12 é"
assert shared["empty"] == ""
assert shared["exact"] == "a" * 65536
print("shared string results match; CPython evaluates the starred argument before the keyword")

assert run("quote")["out"] == '\'a"b\''
print("quote: CPython selected single quotes")

for name, result in [
    ("element", "first"),
    ("nonempty_spec", "valu"),
    ("spec", "'value'"),
    ("ascii_conversion", "'value'"),
    ("too_large", "a" * 65536 + "z"),
    ("unicode_repr", "'é'"),
    ("aggregate", "[None]"),
]:
    assert run(name, events=[1, 2])["out"] == result
    print(f"{name}: CPython produced the expected result")

for name, kind in [
    ("auto_then_manual", ValueError),
    ("manual_then_auto", ValueError),
    ("index", IndexError),
    ("empty_conversion", ValueError),
    ("attribute", AttributeError),
    ("nested", ValueError),
    ("unmatched_open", ValueError),
    ("single_close", ValueError),
    ("late_error", KeyError),
    ("spread", TypeError),
]:
    run(name, kind, [1, 2])
run("priority", KeyError, [1, 2, 4, 3, 5])
