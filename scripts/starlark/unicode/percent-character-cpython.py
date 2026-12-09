"""Check common and distinguishing %c observations on unchanged sources."""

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
    "ascii": "A",
    "paired": "é/🙂",
    "named": "é:🙂",
    "boundaries": "".join(map(chr, [0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF])),
    "replacement": "�/�",
    "at_cap": "a" * 65532 + "🙂",
    "numeric": 2,
}.items():
    assert shared[name] == want, name
assert len(shared["at_cap"].encode("utf-8")) == 65536
print("shared scalar, tuple, mapping, numeric modulo and 65536-byte outputs match")

surrogates = run("surrogate")["out"]
assert list(map(ord, surrogates)) == [0xD800, 0xDFFF]
assert surrogates.encode("utf-8", "surrogatepass") == bytes.fromhex("ed a0 80 ed bf bf")
assert run("bool", events=[1, 2])["out"] == chr(1)
assert run("oversized", events=[1, 2])["out"].encode("utf-8") == b"a" * 65533 + "🙂".encode("utf-8")
print("CPython preserves surrogate code points, accepts bool, and produces 65537 bytes")

for name, error, message in [
    ("negative", OverflowError, "%c arg not in range"),
    ("past_max", OverflowError, "%c arg not in range"),
    ("bignum", OverflowError, "%c arg not in range"),
    ("float", TypeError, "%c requires int or char"),
    ("empty", TypeError, "%c requires int or char"),
    ("two_scalars", TypeError, "%c requires int or char"),
    ("no_arg", TypeError, "not enough arguments"),
    ("extra_arg", TypeError, "not all arguments converted"),
    ("missing_name", KeyError, "x"),
    ("named_type", TypeError, "%c requires int or char"),
    ("late_character", TypeError, "%c requires int or char"),
    ("first_character", TypeError, "%c requires int or char"),
]:
    run(name, error, message, [1, 2])
