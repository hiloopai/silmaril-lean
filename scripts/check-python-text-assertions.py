# SPDX-License-Identifier: MIT
"""Compare checked stock text assertions with CPython 3.13.5."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


SUPPORT = runpy.run_path(str(Path(__file__).with_name("check-python-sequence-unpack.py")))
STOCK = SUPPORT["STOCK"]
Control = SUPPORT["Control"]
verify_python = SUPPORT["verify_python"]
PINS = {
    "teststrings4.py": "851069e0771d5e053941547b7b8c1f219a76d4d4f94f9ec8b4ccbc3d09fb3abe",
    "teststrings7.py": "7a85375130f5ad68def8dc407b5d668524ecc775167e6a03e5c1bd03ef2f42dc",
    "teststrings9.py": "2daf978c583f1107d4a33ca928e984be189ab7b4bfa538a09034a6fa23920fe9",
}

LEAN = SUPPORT["LEAN"] + """
private def textFailure (kind : Core.Closure.ExceptionClass) (message : String) : RuntimeError :=
  .raisedInstance (.message kind (Core.Text.ofString message))
"""

CONTROLS = (
    Control("code points, overlapping separators and absence", r"""
assert "aaaa".partition("aaa") == ("", "aaa", "a")
assert "aaaa".rpartition("aaa") == ("a", "aaa", "")
assert "💡a💡".rpartition("💡") == ("💡a", "💡", "")
assert "a\ud800b"[-2] == "\ud800"
assert "a\ud800b"[::-1] == "b\ud800a"
assert "hi".partition("high") == ("hi", "", "")
""", """
#guard verifyIndex pythonSource none 6 [] [] [] true emptySpace
""", {}),
    Control("a true condition skips the alternative and message", """
x = 4
assert ([1] or ("x"[5] == "x")), ([2] and "m"[5])
late = 8
""", """
#guard verifyIndex pythonSource none 1 [flatListCell 0 [1]]
  [("x", .int 4), ("late", .int 8)] [] true emptySpace
""", {"x": 4, "late": 8}),
    Control("a failed condition evaluates a text message once", """
x = 4
assert ([1] and "x"[0] == "y"), ([2] and "message"[0])
late = 8
""", """
#guard verifyIndex pythonSource (some (textFailure .assertionError "m")) 1
  [flatListCell 0 [1], flatListCell 1 [2]] [("x", .int 4)] ["late"] true emptySpace
""", {"x": 4}, (AssertionError, "m"), ("late",)),
    Control("a message error replaces the assertion and retains its effects", """
x = 4
assert ([] and "x"[5]), ([2] and "message"[50])
late = 8
""", """
#guard verifyIndex pythonSource (some (textFailure .indexError "string index out of range")) 1
  [flatListCell 0 [], flatListCell 1 [2]] [("x", .int 4)] ["late"] true emptySpace
""", {"x": 4}, (IndexError, "string index out of range"), ("late",)),
    Control("a failed condition operand skips its sibling and message", """
x = 4
assert ("x"[5] or [1]), ([2] and "message"[0])
late = 8
""", """
#guard verifyIndex pythonSource (some (textFailure .indexError "string index out of range")) 1
  [] [("x", .int 4)] ["late"] true emptySpace
""", {"x": 4}, (IndexError, "string index out of range"), ("late",)),
    Control("an empty separator raises before the right comparison operand", """
x = 4
assert "test".rpartition("") == [1]
late = 8
""", """
#guard verifyIndex pythonSource (some (textFailure .valueError "empty separator")) 1
  [] [("x", .int 4)] ["late"] true emptySpace
""", {"x": 4}, (ValueError, "empty separator"), ("late",)),
    Control("partition reads the actual separator and raises its stock TypeError", """
separator = 5
assert "test".partition(separator) == [1]
late = 8
""", """
#guard verifyIndex pythonSource (some (textFailure .typeError "must be str, not int")) 1
  [] [("separator", .int 5)] ["late"] true emptySpace
""", {"separator": 5}, (TypeError, "must be str, not int"), ("late",)),
    Control("a protected assertion preserves the reached heap and cleans its target", """
x = 4
try:
    assert not "yes"[0], ([2] and "message"[0])
except AssertionError as failure:
    caught = x
finally:
    cleaned = x
""", """
#guard verifyIndex pythonSource none 1 [flatListCell 0 [2]]
  [("x", .int 4), ("caught", .int 4), ("cleaned", .int 4)] ["failure"] true
  (exceptionSpace "AssertionError" .assertionError)
""", {"x": 4, "caught": 4, "cleaned": 4}, absent=("failure",), supply=(AssertionError,)),
    Control("a message-free false comparison raises the ordinary assertion", """
assert "a"[0] == "b"
late = 8
""", """
#guard verifyIndex pythonSource (some .assertionError) 1 [] [] ["late"] true emptySpace
""", {}, (AssertionError, ""), ("late",)),
)


def pinned_controls(upstream):
    root = "tests/python/programs/original/k-python/programs"
    for name, digest in PINS.items():
        source = STOCK["SUITE"]["pinned_source"](upstream, f"{root}/{name}", digest)
        if name == "teststrings7.py":
            yield Control(name, source, """
#guard verifyIndex pythonSource none 8 [] [] [] true emptySpace
#guard verifyIndex pythonSource none 8 [] [] [] true Seeded.legacySeed
""", {})
            continue
        expected = {"y": 6} if name == "teststrings4.py" else {}
        globals_check = '[("y", .int 6)]' if expected else "[]"
        guard = f"""
#guard verifyIndex pythonSource none 3 [] {globals_check} [] true (exceptionSpace "TypeError" .typeError)
#guard verifyIndex pythonSource (some (.nameError "TypeError")) 3 [] [] ["y"] true emptySpace
#guard verifyIndex pythonSource (some (.nameError "TypeError")) 3 [] [] ["y"] true Seeded.legacySeed
"""
        verify_python(Control(name, source, "", {}, (NameError, "name 'TypeError' is not defined"),
                              ("y",)), "empty")
        yield Control(name, source, guard, expected, supply=(TypeError,))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(
        ["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    tests = [*pinned_controls(args.upstream), *CONTROLS]
    for test in tests:
        for placement in ("builtin", "preamble"):
            verify_python(test, placement)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as directory:
        fixture = Path(directory) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](
            fixture, fixture.with_suffix(".lean"), [(test.source, test.lean) for test in tests], LEAN,
            extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "pins": PINS,
                      "checks": [test.label for test in tests]}))


if __name__ == "__main__":
    main()
