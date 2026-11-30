# SPDX-License-Identifier: MIT
"""Compare checked discarded calls and the object-class cutoff with CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
FIXTURES = HERE.parent / "tests/languages/python/source-module-entry"
CALL = runpy.run_path(str(FIXTURES / "check_return_local_call.py"))
INTAKE = runpy.run_path(str(FIXTURES.parent / "source-scope/check_intake.py"))
SUITE = runpy.run_path(str(FIXTURES / "check_seeded_run.py"))

LEAN = """
open Silmaril.Languages.Python
open Compile.ModuleEntry.Functions.Run
open Core.Module.SeededCall

private def inputHeap : Core.Closure.Heap :=
  ⟨1, fun address => if address == 0 then some (.int 37) else none⟩

private def checkHeap (heap : Core.Closure.Heap) (last : Int) : Bool :=
  heap.next == 2 &&
  (heap.contents 0).map Seeded.seededValue == some (.int 37) &&
  (heap.contents 1).map Seeded.seededValue == some (.int last)

private def reaches (source : Source.Module) (ordinary : Completion)
    (seeded : Except Seeded.ModuleFailure Unit) (callResult : Result) (last : Int)
    (tail : Option Value) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let (events, result) := runPrefix compiled.table 256 (.ready (seed .empty inputHeap) compiled.instructions)
  let .finished session completion := result | return false
  let completed := events.filterMap fun event => match event with
    | .complete value => some (value.map Seeded.seededValue)
    | _ => none
  let expectedComplete := callResult.mapError fun
    | .raised (.runtime error) => error
    | _ => .assertionError
  let checkProfile (space : Namespace) : Bool :=
    let result := Seeded.run space compiled inputHeap
    result.completion == seeded && checkHeap result.heap last &&
      result.residual.builtins == space.builtins &&
      lookupBinding result.residual.moduleGlobals "tail" == tail &&
      result.calls.all (·.observation.caught.isNone) &&
      result.calls.map (fun call => (call.callee, call.observation.result)) == [("outer", callResult)]
  return completion == ordinary && checkHeap session.heap last && completed == [expectedComplete] &&
    (session.globals "tail").map Seeded.seededValue == tail &&
    [Namespace.empty, Seeded.legacySeed .builtin, Seeded.legacySeed .preamble].all checkProfile
"""

COLLECT = """def collect(a, b):
    assert a == 4
    assert b == 7
    return 99
"""

OUTER = """def outer():
    reached = 4
    def keep():
        return reached
    CALL
    reached = 9
    assert reached == 9
outer()
tail = 11
"""


def cpython(source, *, seed=None, preamble=False):
    seed = seed or {}
    namespace = dict(seed if preamble else {}, __builtins__={} if preamble else seed)
    cells = []

    def trace(frame, event, _):
        if frame.f_code.co_filename == "<positional discard>" and frame.f_code.co_name == "outer" and event == "return":
            reached = frame.f_locals.get("reached")
            cells.append(reached)
        return trace

    saved = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, "<positional discard>", "exec", dont_inherit=True, optimize=0), namespace)
    except NameError as error:
        completion = ("missing", error.name)
    except TypeError as error:
        completion = ("type", error.args[0])
    else:
        completion = None
    finally:
        sys.settrace(saved)
    return completion, namespace, cells


def controls():
    cases = [
        ("collect(reached, right)", COLLECT, None, None),
        ("absent(first, second)", "", ("missing", "absent"), '.nameError "absent"'),
        ("collect(first, second)", COLLECT, ("missing", "first"), '.nameError "first"'),
        ("collect(first, second)", "collect = 0\n", ("missing", "first"), '.nameError "first"'),
        ("collect(reached, right)", "collect = 0\n", ("type", "'int' object is not callable"), ".notCallable"),
        ("collect(reached)", COLLECT, ("type", "collect() missing 1 required positional argument: 'b'"),
         ".positionalArity 2 1"),
        ("saved(reached, right)", COLLECT + "saved = collect\ncollect = 0\n", None, None),
    ]
    for call, prefix, expected, error in cases:
        source = "right = 7\n" + prefix + OUTER.replace("CALL", call)
        status, namespace, cells = cpython(source)
        assert status == expected and cells == ([9] if error is None else [4])
        assert namespace.get("tail") == (11 if error is None else None)
        if error is None:
            yield source, "#guard reaches pythonSource .normal (.ok ()) (.ok .none) 9 (some (.int 11))"
        else:
            failure = f".error (.raised (.runtime ({error})))"
            yield source, f"#guard reaches pythonSource (.raised ({error})) ({failure}) ({failure}) 4 none"


def metadata():
    source = """def check(arg):
    local = first
    target(arg, last, local)
"""
    _, names, _ = cpython(source)
    code = names["check"].__code__
    assert code.co_names == ("first", "target", "last")
    assert code.co_varnames == ("arg", "local")
    return source, """#guard match compile pythonSource with
  | .ok compiled => match compiled.entries with
    | [entry] => (entry.definition.codeNames.map (·.names)) == some ["first", "target", "last"] &&
        entry.definition.varnames == some ["arg", "local"]
    | _ => false
  | .error _ => false"""


def pinned_helpers(upstream, extra_names=()):
    path = "tests/python/evaluation/programs.py"
    harness = SUITE["pinned_source"](upstream, path,
        "55091465bd9ff2b6f784d31b48798f50dfffb98b712e22c96fe4092b6e4eb37f")
    preamble, = (ast.literal_eval(statement.value) for statement in ast.parse(harness).body
                 if isinstance(statement, ast.Assign) and any(
                     isinstance(target, ast.Name) and target.id == "LAMBDA_PY_PREAMBLE"
                     for target in statement.targets))
    path = "rigorous/semantics/python/basis/source/builtins.py"
    basis = SUITE["pinned_source"](upstream, path,
        "da4e72c25a0c6eb0ca3978cf4fd2ecdfbf9740cdfdec5fc39496843ea249efec")
    names = {"___assertEqual", "___assertRaises", *extra_names}
    for source in (basis, preamble):
        definitions = [node for node in ast.parse(source).body
                       if isinstance(node, ast.FunctionDef) and node.name in names]
        assert {node.name for node in definitions} == names
        namespace = {"__builtins__": {"AssertionError": AssertionError}}
        exec(compile(ast.Module(body=definitions, type_ignores=[]), "<pinned helpers>", "exec",
                     dont_inherit=True, optimize=0), namespace)
        yield {name: namespace[name] for name in names}


def pin_cases(upstream):
    relative = "tests/python/programs/original/lambda-py/python-reference/types/test_object_class.py"
    raw = (upstream / relative).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "b8bfecc2020e6a2380a2fa7d74f3c246e798f0afdc13d08f81a4face5669af5d"
    source = raw.decode()
    lines = source.splitlines(keepends=True)
    prefix = "".join(lines[:4])
    builtin, preamble = pinned_helpers(upstream)
    placements = (({}, False), ({}, False), (builtin, False), (preamble, True))
    for seed, global_seed in placements:
        status, _, _ = cpython(source, seed=seed, preamble=global_seed)
        assert status == ("missing", "object")
    for seed, global_seed in (({}, False), (builtin, False), (preamble, True)):
        status, _, _ = cpython(prefix + "\ntest_object_class()\n", seed={"object": object, **seed},
                               preamble=global_seed)
        assert status == (None if seed else ("missing", "___assertEqual"))
    yield source, """#guard match compile pythonSource with
  | .error (.source (.functionBody .expressionShape)) => true
  | _ => false"""
    yield prefix, "#guard (compile pythonSource).isOk"
    yield "".join(lines[:3]), "#guard (compile pythonSource).isOk"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5)
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == SUITE["UPSTREAM_REVISION"]
    fixtures = [*controls(), metadata()]
    with tempfile.TemporaryDirectory() as temporary:
        source = Path(temporary) / "Fixture.py"
        INTAKE["check_lean_batch"](source, source.with_suffix(".lean"), fixtures + list(pin_cases(args.upstream)),
                                   LEAN, extra_imports=CALL["IMPORTS"])
    print(json.dumps({"cpython": "3.13.5", "reached_controls": len(fixtures), "checked_pin_prefix": 4}))
