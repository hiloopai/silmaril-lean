# SPDX-License-Identifier: MIT
"""Check same-frame try/except suites and ordered stock filters against CPython."""

import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
from textwrap import dedent, indent


STOCK = runpy.run_path(str(Path(__file__).with_name("check-python-stock-object.py")))
TRY_LEAN = """
private def trySpace (placement : Seeded.SeedPlacement) : Namespace :=
  let classes : Bindings := [
    ("Exception", .exceptionClass .exception), ("AssertionError", .exceptionClass .assertionError),
    ("AttributeError", .exceptionClass .attributeError), ("TypeError", .exceptionClass .typeError),
    ("NameError", .exceptionClass .nameError), ("RuntimeError", .exceptionClass .runtimeError),
    ("Bad", .int 7), ("BadTuple", .returnedTuple [.int 7])]
  Seeded.stockObjectSeed <| match placement with
  | .builtin => { Namespace.empty with builtins := classes }
  | .preamble => { Namespace.empty with moduleGlobals := classes }

private def reachedTryHeap (heap : Core.Closure.Heap) (marker : Int) : Bool :=
  heap.next == 3 && heap.hasStockObject ⟨1⟩ &&
    (heap.contents 0).map Seeded.seededValue == some (.int 37) &&
    (heap.contents 2).map Seeded.seededValue == some (.int marker)

private def linkedTry (source : Source.Module) (marker : Int) (ordinary : Completion)
    (seeded : Except Seeded.ModuleFailure Unit) (receipt : Option Result) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let check (placement : Seeded.SeedPlacement) : Bool := Id.run do
    let space := trySpace placement
    let (_, state) := runPrefix compiled.table 256
      (.ready (Seeded.callbackSession space startingHeap) compiled.instructions)
    let .finished session status := state | return false
    let result := Seeded.run space compiled startingHeap
    let expectedTail := if seeded.isOk then some (.int 9) else none
    return status == ordinary && result.completion == seeded &&
      reachedTryHeap session.heap marker && reachedTryHeap result.heap marker &&
      result.residual.builtins == space.builtins &&
      (session.globals "prior").map Seeded.seededValue == some (.stockObject ⟨1⟩) &&
      result.residual.lookupGlobal "prior" == some (.stockObject ⟨1⟩) &&
      (session.globals "tail").map Seeded.seededValue == expectedTail &&
      result.residual.lookupGlobal "tail" == expectedTail &&
      session.lists == .empty && result.lists == .empty &&
      (session.globals "exercise").isSome && (result.residual.lookupGlobal "exercise").isSome &&
      result.calls.all (·.observation.caught.isNone) &&
      result.calls.map (fun call => (call.callee, call.observation.result)) ==
        [("object", .ok (.stockObject ⟨1⟩))] ++ receipt.toList.map ("exercise", ·)
  return check .builtin && check .preamble
"""

LEAN = STOCK["LEAN"] + TRY_LEAN

CLASSES = {
    "Exception": Exception, "AssertionError": AssertionError, "AttributeError": AttributeError,
    "TypeError": TypeError, "NameError": NameError, "RuntimeError": RuntimeError,
    "Bad": 7, "BadTuple": (7,),
}
FILTER_TYPE_ERROR = "catching classes that do not inherit from BaseException is not allowed"


def execute(source, preamble):
    builtins = {"object": object}
    namespace = {"__builtins__": builtins}
    (namespace if preamble else builtins).update(CLASSES)
    markers = []

    def trace(frame, event, _):
        if frame.f_code.co_filename == "<linked try>" and frame.f_code.co_name == "exercise" and event == "return":
            markers.append(frame.f_locals["marker"])
        return trace

    saved_trace = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, "<linked try>", "exec", dont_inherit=True, optimize=0), namespace)
    except NameError as error:
        outcome = ("name", error.name)
    except TypeError as error:
        outcome = ("type", error.args[0])
    except AssertionError as error:
        outcome = ("assert", error.args)
    except AttributeError as error:
        outcome = ("attribute", error.args)
    else:
        outcome = None
    finally:
        sys.settrace(saved_trace)
    assert type(namespace["prior"]) is object and callable(namespace["exercise"])
    assert namespace.get("tail") == (9 if outcome is None else None)
    assert len(markers) == 1
    return outcome, markers[0]


def fixture(suite):
    return ("prior = object()\ndef exercise():\n    marker = 2\n    def read():\n        return marker\n"
            + indent(dedent(suite).strip() + "\n", "    ") + "exercise()\ntail = 9\n")


def cases(upstream):
    controls = [
        ("""
        try:
            marker = 7
            assert False
            marker = 99
        except (AttributeError, AssertionError):
            assert marker == 7
            marker = 8
        except Missing:
            marker = 91
        else:
            marker = 90
        assert marker == 8
        """, 8, None, None),
        ("""
        try:
            marker = 7
        except Missing:
            marker = 90
        else:
            assert marker == 7
            marker = 8
        assert marker == 8
        """, 8, None, None),
        ("""
        kind = TypeError
        try:
            kind = AssertionError
            marker = 7
            assert False
        except kind:
            assert marker == 7
            marker = 8
        """, 8, None, None),
        ("""
        try:
            marker = 7
            assert False
        except (AttributeError, TypeError):
            marker = 90
        except Exception:
            marker = 8
        """, 8, None, None),
        ("""
        try:
            marker = 7
            assert False
        except (AssertionError, Bad):
            marker = 90
        except Exception:
            marker = 91
        """, 7, ("type", FILTER_TYPE_ERROR), ".invalidHandlerClass"),
        ("""
        try:
            marker = 7
            assert False
        except (Bad, Missing):
            marker = 90
        """, 7, ("name", "Missing"), '.nameError "Missing"'),
        ("""
        try:
            marker = 7
            assert False
        except (FirstMissing, LaterMissing):
            marker = 90
        """, 7, ("name", "FirstMissing"), '.nameError "FirstMissing"'),
        ("""
        try:
            marker = 7
            assert False
        except ():
            marker = 90
        except:
            marker = 8
        """, 8, None, None),
        ("""
        try:
            marker = 7
            assert missing_body
        except NameError:
            marker = 8
            raise
        except Missing:
            marker = 90
        """, 8, ("name", "missing_body"), '.nameError "missing_body"'),
        ("""
        try:
            marker = 7
            assert False
        except AssertionError:
            marker = 8
            assert missing_handler
        except NameError:
            marker = 90
        """, 8, ("name", "missing_handler"), '.nameError "missing_handler"'),
        ("""
        try:
            marker = 7
        except NameError:
            marker = 90
        else:
            marker = 8
            assert missing_else
        """, 8, ("name", "missing_else"), '.nameError "missing_else"'),
        ("""
        try:
            marker = 7
            assert False
        except TypeError:
            marker = 90
        """, 7, ("assert", ()), ".assertionError"),
        ("""
        try:
            marker = 7
            raise
        except RuntimeError:
            marker = 8
        """, 8, None, None),
    ]
    for suite, marker, expected, error in controls:
        source = fixture(suite)
        for placement in (False, True):
            assert execute(source, placement) == (expected, marker), suite
        if error is None:
            ordinary, seeded, receipt = ".normal", ".ok ()", "some (.ok .none)"
        else:
            ordinary = f".raised ({error})"
            raised = ".assertionError .empty" if error == ".assertionError" else f".runtime ({error})"
            call = f".error (.raised ({raised}))"
            seeded = f"({call} : Result).map (fun _ => ()) |>.mapError Seeded.ModuleFailure.ofCall"
            receipt = f"some ({call})"
        yield source, f'#guard linkedTry pythonSource {marker} ({ordinary}) ({seeded}) ({receipt})'

    faults = [
        ("""
        try:
            marker = 7
            assert False
        except BadTuple:
            marker = 90
        except Exception:
            marker = 91
        """, (("type", FILTER_TYPE_ERROR), 7), "unsupportedHandlerFilter"),
        ("""
        try:
            marker = 7
            assert Bad.__class__
            marker = 8
        except:
            marker = 90
        """, (None, 8), "unsupportedStockClassReceiver"),
    ]
    for suite, expected, fault in faults:
        source = fixture(suite)
        for placement in (False, True):
            assert execute(source, placement) == expected
        yield source, f"""#guard linkedTry pythonSource 7 (.executorFault .{fault})
  (.error (.directCallFault .{fault})) none"""

    raw = STOCK["SUITE"]["pinned_source"](upstream,
        "tests/python/programs/original/lambda-py/python-reference/types/test_object_class.py",
        "b8bfecc2020e6a2380a2fa7d74f3c246e798f0afdc13d08f81a4face5669af5d")
    lines = raw.splitlines(keepends=True)
    yield "".join(lines[:9]) + "\n" + lines[-1], "#guard (compile pythonSource).isOk"
    yield "".join(lines[:16]) + "\n" + lines[-1], "#guard (compile pythonSource).isOk"
    yield raw, "#guard !(compile pythonSource).isOk"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == STOCK["SUITE"]["UPSTREAM_REVISION"]
    fixtures = list(cases(args.upstream))
    with tempfile.TemporaryDirectory() as temporary:
        fixture_path = Path(temporary) / "Fixture.py"
        STOCK["INTAKE"]["check_lean_batch"](fixture_path, fixture_path.with_suffix(".lean"), fixtures, LEAN,
                                            extra_imports=STOCK["IMPORTS"])
    print(json.dumps({"cpython": "3.13.5", "controls": len(fixtures) - 3,
                      "compiled_pin_prefix": 16, "full_pin_admitted": False}))
