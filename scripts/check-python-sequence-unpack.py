# SPDX-License-Identifier: MIT
"""Compare the checked module unpacking profile with CPython 3.13.5."""

import argparse
from dataclasses import dataclass
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


SUPPORT = runpy.run_path(str(Path(__file__).with_name("check-python-declared-global-writes.py")))
STOCK = SUPPORT["STOCK"]
PINS = {
    "testassign5.py": ("24d248f9c37350b83e7b4fa6574ced7d643227aa1ed9520962f7e36995a324a7", TypeError),
    "testassign6.py": ("856c8181badff16d9210c4c1627bac4533c4c598c98065ac1008c626ea0c6442", ValueError),
    "testassign7.py": ("093626da0d18a681d9197b6257f21133f2384911bf7fd5a4ffff1bd22f3ae383", ValueError),
}

LEAN = SUPPORT["LEAN"] + """
private def exceptionSpace (name : String) (kind : Core.Closure.ExceptionClass)
    (placement : Seeded.SeedPlacement) : Namespace :=
  let bindings : Bindings := [(name, .exceptionClass kind)]
  match placement with
  | .builtin => ⟨[], bindings⟩
  | .preamble => ⟨bindings, []⟩

private def unpackFailure (kind : Core.Closure.ExceptionClass) (message : String) : RuntimeError :=
  .raisedInstance (.message kind (Core.Text.ofString message))
"""


@dataclass(frozen=True)
class Control:
    label: str
    source: str
    lean: str
    globals: dict
    exception: tuple | None = None
    absent: tuple = ()
    supply: tuple = ()
    aliases: tuple = ()


CONTROLS = (
    Control("live list and repeated destination aliases", """\
sequence = [[4], 7, 8]
child = sequence[0]
reached = 0
def source():
    global reached
    reached = reached + 1
    return sequence
[alias, last, last] = source()
alias.append(9)
assert child == [4, 9]
assert last == 8
""", """
#guard verifyIndex pythonSource none 5 []
  [("last", .int 8), ("reached", .int 1), ("alias", flatListCell 0 [4])] [] false emptySpace 1
""", {"child": [4, 9], "last": 8, "reached": 1}, aliases=(("child", "alias"),)),
    Control("caught too-many error retains RHS writes and cleanup", """\
x = 1
y = 2
sequence = [7, 8, 9]
def source():
    global marker
    marker = 17
    return sequence
try:
    x, y = source()
except ValueError as error:
    caught = marker
finally:
    cleaned = marker
""", """
#guard verifyIndex pythonSource none 2 [flatListCell 0 [7, 8, 9]]
  [("x", .int 1), ("y", .int 2), ("marker", .int 17), ("caught", .int 17), ("cleaned", .int 17)]
  ["error"] true (exceptionSpace "ValueError" .valueError) 1
""", {"x": 1, "y": 2, "marker": 17, "caught": 17, "cleaned": 17}, absent=("error",), supply=(ValueError,)),
    Control("uncaught too-few error retains the reached RHS allocation", """\
x = 5
x, y = [1]
later = 9
""", """
#guard verifyIndex pythonSource
  (some (unpackFailure .valueError "not enough values to unpack (expected 2, got 1)"))
  1 [flatListCell 0 [1]] [("x", .int 5)] ["y", "later"] true emptySpace 0
""", {"x": 5}, (ValueError, "not enough values to unpack (expected 2, got 1)"), ("y", "later")),
    Control("uncaught non-iterable scalar", """\
x, y = False
""", """
#guard verifyIndex pythonSource
  (some (unpackFailure .typeError "cannot unpack non-iterable bool object")) 1 [] [] ["x", "y"] true emptySpace 0
""", {}, (TypeError, "cannot unpack non-iterable bool object"), ("x", "y")),
    Control("uncaught too-many error follows ordinary tuple preparation", """\
src = 7, 8, 9
x, y = src
""", """
#guard verifyIndex pythonSource
  (some (unpackFailure .valueError "too many values to unpack (expected 2)")) 1 [] [] ["x", "y"]
  false emptySpace 0
""", {}, (ValueError, "too many values to unpack (expected 2)"), ("x", "y")),
)


def verify_python(control, placement):
    namespace = {"__builtins__": {}}
    bindings = namespace if placement == "preamble" else namespace["__builtins__"]
    bindings.update((exc.__name__, exc) for exc in control.supply)
    observed = None
    try:
        exec(compile(control.source, control.label, "exec", dont_inherit=True), namespace)
    except Exception as exc:
        observed = type(exc), str(exc)
    assert observed == control.exception, (control.label, placement, observed, control.exception)
    for name, expected in control.globals.items():
        assert namespace[name] == expected, (control.label, placement, name, namespace[name])
    assert all(name not in namespace for name in control.absent), (control.label, placement, namespace)
    for first, second in control.aliases:
        assert namespace[first] is namespace[second], (control.label, placement, first, second)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == "cpython" and sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(
        ["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    pin_root = "tests/python/programs/original/k-python/programs"
    tests = []
    for name, (digest, error) in PINS.items():
        source = STOCK["SUITE"]["pinned_source"](args.upstream, f"{pin_root}/{name}", digest)
        kind = "typeError" if error is TypeError else "valueError"
        targets = '["x", "y", "z"]' if name == "testassign6.py" else '["x", "y"]'
        test = Control(name, source, f"""
#guard verifyIndex pythonSource none 1 [] [] {targets} true (exceptionSpace "{error.__name__}" .{kind})
#guard verifyIndex pythonSource (some (.nameError "{error.__name__}")) 1 [] [] {targets} true emptySpace
#guard verifyIndex pythonSource (some (.nameError "{error.__name__}")) 1 [] [] {targets} true Seeded.legacySeed
""", {}, absent=("x", "y", "z"), supply=(error,))
        tests.append(test)
        verify_python(Control(name, source, "", {}, (NameError, f"name '{error.__name__}' is not defined"),
                              test.absent), "empty")
    tests.extend(CONTROLS)
    for test in tests:
        for placement in ("builtin", "preamble"):
            verify_python(test, placement)
    finite = "Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs"
    imports = (*STOCK["IMPORTS"], f"import {finite}", f"meta import {finite}")
    with tempfile.TemporaryDirectory() as directory:
        source_path = Path(directory) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](
            source_path, source_path.with_suffix(".lean"),
            [(test.source, test.lean) for test in tests], LEAN, extra_imports=imports)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision,
                      "pins": {name: digest for name, (digest, _) in PINS.items()},
                      "checks": [test.label for test in tests]}))


if __name__ == "__main__":
    main()
