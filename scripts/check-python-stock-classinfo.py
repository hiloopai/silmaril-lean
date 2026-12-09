# SPDX-License-Identifier: MIT
"""Compare the checked stock class tests with CPython 3.13.5."""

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
BINDINGS = (isinstance, issubclass, int, bool, float, tuple, dict, object, type, TypeError)
PINS = {
    "testisinstance2.py": ("d07176db49a4d1c59c5344617f6681c7a75f4b86b01ecfdab8eda5e1f7921afa", "isinstance"),
    "testissubclass2.py": ("590d6037efbc6e50d43673563c2536ad369fa5bde3640af294625e2b88deef46", "issubclass"),
}

LEAN = SUPPORT["LEAN"] + """
private def stockClassTestSpace (placement : Seeded.SeedPlacement) : Namespace :=
  let bindings : Bindings := [("isinstance", .builtin .isinstance), ("issubclass", .builtin .issubclass),
    ("int", .builtin .int), ("bool", .builtin .bool), ("float", .builtin .float),
    ("tuple", .builtin .tuple), ("dict", .builtin .dict), ("object", .stockObjectClass),
    ("type", .stockTypeClass), ("TypeError", .exceptionClass .typeError)]
  match placement with
  | .builtin => ⟨[], bindings⟩
  | .preamble => ⟨bindings, []⟩

private def classError (message : String) : RuntimeError :=
  .raisedInstance (.message .typeError (Core.Text.ofString message))
"""

CONTROLS = (
    Control("stock object, numeric ancestry, and class instances", """
assert isinstance(object(), (int, object))
assert isinstance(int, type)
assert not isinstance(5, tuple)
assert issubclass(bool, int)
assert not issubclass(int, bool)
assert not issubclass(5, ((),))
""", """
#guard verifyIndex pythonSource none 6 [.stockObject ⟨0⟩] [] [] true stockClassTestSpace
""", {}, supply=BINDINGS),
    Control("tuple operands are all prepared before the first match", """
assert isinstance(object(), (object, (object(), 5)))
assert issubclass(bool, (int, (object(),)))
""", """
#guard verifyIndex pythonSource none 2 [.stockObject ⟨0⟩, .stockObject ⟨1⟩, .stockObject ⟨2⟩]
  [] [] true stockClassTestSpace
""", {}, supply=BINDINGS),
    Control("preceding invalid leaf raises after the suffix was prepared", """
marker = 8
assert isinstance(5, ((), (1, object()), int))
late = 1
""", """
#guard verifyIndex pythonSource
  (some (classError "isinstance() arg 2 must be a type, a tuple of types, or a union")) 1
  [.stockObject ⟨0⟩] [("marker", .int 8)] ["late"] true stockClassTestSpace
""", {"marker": 8}, (TypeError, "isinstance() arg 2 must be a type, a tuple of types, or a union"),
            ("late",), BINDINGS),
    Control("the first invalid subclass operand takes precedence", """
assert issubclass(5, ((0,), object()))
""", """
#guard verifyIndex pythonSource (some (classError "issubclass() arg 1 must be a class")) 1
  [.stockObject ⟨0⟩] [] [] true stockClassTestSpace
""", {}, (TypeError, "issubclass() arg 1 must be a class"), supply=BINDINGS),
    Control("a reached argument error skips later classinfo operands", """
assert isinstance(object(), (object, missing, object()))
""", """
#guard verifyIndex pythonSource (some (.nameError "missing")) 1 [.stockObject ⟨0⟩]
  [] [] true stockClassTestSpace
""", {}, (NameError, "name 'missing' is not defined"), supply=BINDINGS),
    Control("live callee rebinding and caught invalid classinfo", """
isinstance = issubclass
assert isinstance(bool, (int,))
try:
    assert isinstance(int, (object(), int))
except TypeError as exc:
    caught = 7
finally:
    cleaned = 8
""", """
#guard verifyIndex pythonSource none 2 [.stockObject ⟨0⟩]
  [("isinstance", .builtin .issubclass), ("caught", .int 7), ("cleaned", .int 8)] ["exc"] true stockClassTestSpace
""", {"isinstance": issubclass, "caught": 7, "cleaned": 8}, absent=("exc",), supply=BINDINGS),
    Control("shadowed noncallable is rejected after its arguments", """
isinstance = 42
assert isinstance(object(), (object(),))
""", """
#guard verifyIndex pythonSource (some (classError "'int' object is not callable")) 1
  [.stockObject ⟨0⟩, .stockObject ⟨1⟩] [("isinstance", .int 42)] [] true stockClassTestSpace
""", {"isinstance": 42}, (TypeError, "'int' object is not callable"), supply=BINDINGS),
    Control("failure resolving the callee precedes subject or classinfo effects", """
assert isinstance(object(), (object(),))
""", """
#guard verifyIndex pythonSource (some (.nameError "isinstance")) 1 [] [] [] true
  (fun _ => ⟨[], [("object", .stockObjectClass)]⟩)
""", {}, (NameError, "name 'isinstance' is not defined"), supply=(object,)),
)


def pinned_controls(upstream):
    root = "tests/python/programs/original/k-python/programs"
    for name, (digest, probe) in PINS.items():
        source = STOCK["SUITE"]["pinned_source"](upstream, f"{root}/{name}", digest)
        guard = f"""
#guard verifyIndex pythonSource none 3 [] [] [] true stockClassTestSpace
#guard verifyIndex pythonSource (some (.nameError "{probe}")) 1 [] [] [] true emptySpace
#guard verifyIndex pythonSource (some (.nameError "{probe}")) 1 [] [] [] true Seeded.legacySeed
"""
        verify_python(Control(name, source, "", {}, (NameError, f"name '{probe}' is not defined")), "empty")
        yield Control(name, source, guard, {}, supply=BINDINGS)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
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
