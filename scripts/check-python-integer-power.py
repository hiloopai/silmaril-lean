# SPDX-License-Identifier: MIT
"""Replay closed integer and reciprocal-dyadic power against CPython 3.13.5."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import struct
import sys
import tempfile

NUMERIC = runpy.run_path(str(Path(__file__).with_name("check-python-numeric-arguments.py")))
PIN = "tests/python/programs/original/lambda-py/python-reference/types/test_pow.py"
SHA256 = "d4847f86391fd6f798398e33c55e18e1aba74ac078c350cda8cc80bb74395478"
HELPER = "___assertEqual"
STOCK = '(initial "legacy_builtin")'


def assert_equal(left, right):
    assert left == right, (left, right)


def bits(value):
    return int.from_bytes(struct.pack('>d', value), 'big')


POWER_PRELUDE = r'''
open Silmaril.Languages.Python
open Core.Module.SeededCall

private def initial (profile : String) : Namespace :=
  Compile.ModuleEntry.Functions.Run.Seeded.legacySeed (if profile == "legacy_preamble" then .preamble else .builtin)

private def raised : Raised → String
  | .runtime (.nameError name) => "NameError:" ++ name
  | _ => "unexpected exception"
'''


POWER_LEAN = r'''
private def floatPairs (source : Source.Module) : Option (List (UInt64 × UInt64)) := do
  let compiled ← (Compile.ModuleEntry.Functions.Run.compile source).toOption
  return compiled.instructions.filterMap fun
    | .call .discard "___assertEqual" [.literal (.float64 left), .literal (.float64 right)]
    | .nestedCall .discard "___assertEqual" [.reciprocalDyadic left, .scalar (.literal (.float64 right))] =>
        some (left.val.bits, right.val.bits)
    | _ => none

private def powerView {scope : Source.Scope} (state : Compile.ModuleEntry.Functions.Run.State scope) :
    Option (String × Nat × Option Core.Module.SeededCall.Value × Nat) :=
  match state with
  | .ready s _ => some ("ready", s.heap.next, (s.heap.contents 0).map
      Compile.ModuleEntry.Functions.Run.Seeded.seededValue, s.heap.globalWrites.length)
  | .finished s completion => some (reprStr completion, s.heap.next, (s.heap.contents 0).map
      Compile.ModuleEntry.Functions.Run.Seeded.seededValue, s.heap.globalWrites.length)
  | _ => none

private def powerPrefixParity (source : Source.Module) : Bool := Id.run do
  let .ok compiled := Compile.ModuleEntry.Functions.Run.compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : Core.Closure.Finite.Executor.CodeRows) (entry, key) =>
    rows.insert key entry) ∅
  let start := Compile.ModuleEntry.Functions.Run.State.ready
    (Compile.ModuleEntry.Functions.Run.seed .empty argumentHeap) compiled.instructions
  return (List.range 64).all fun n =>
    powerView (Compile.ModuleEntry.Functions.Run.runPrefix compiled.table n start).2 ==
    powerView (Compile.ModuleEntry.Functions.Run.runPrefixFinite rows n start).2
'''


CAPTURE_LEAN = r'''
open Compile.ModuleEntry.Functions
open Compile.ModuleEntry.Functions.Run

private def capturedPower (source : Source.Module) (placement : Seeded.SeedPlacement)
    (entries : List Core.Module.Dictionary.NamespaceEntry) (completion : Except Seeded.ModuleFailure Unit)
    (receiptCount : Nat) : Bool := Id.run do
  let .ok compiled := Run.compile source | return false
  let (object, heap) := Core.Closure.Heap.empty.allocate (Core.Closure.namespaceDictionaryData entries)
  let space := Seeded.legacySeed placement
  let result := Seeded.runWithFrameBuiltins space compiled heap ⟨object.address⟩
  return (match completion, result.completion with
    | .ok (), .ok () => true
    | .error (.raised (.runtime .notCallable)), .error (.raised (.runtime .notCallable)) => true
    | .error (.raised (.runtime (.nameError expected))), .error (.raised (.runtime (.nameError got))) => expected == got
    | _, _ => false) && result.calls.length == receiptCount && result.heap.next == heap.next &&
    result.residual.moduleGlobals == space.moduleGlobals && result.residual.builtins == space.builtins
'''


def check_power(source, paths, *guards):
    source_path, lean_path = paths
    NUMERIC['INTAKE']['emit'](source_path, lean_path, source)
    NUMERIC['INTAKE']['check_lean'](lean_path, POWER_PRELUDE + NUMERIC['ARGUMENT_LEAN'] + POWER_LEAN
                                   + CAPTURE_LEAN + '\n'.join(guards),
                                   extra_imports=NUMERIC['SUITE']['IMPORTS'])


def reached(source, builtins, initial, helper):
    trace = []

    def profile(frame, event, _):
        if event == 'call' and frame.f_code is helper.__code__:
            trace.append((frame.f_locals['self'], frame.f_locals['other']))

    previous = sys.getprofile()
    try:
        sys.setprofile(profile)
        completion = NUMERIC['cpython'](source, builtins, initial)
    finally:
        sys.setprofile(previous)
    return completion, trace


def replay(checkout, paths):
    source = NUMERIC['SUITE']['pinned_source'](checkout, PIN, SHA256)
    helper = runpy.run_path(str(Path(__file__).with_name('check-python-dictionary-callback.py')))['helpers'](checkout)[HELPER]
    missing = f'NameError:{HELPER}'
    values = [(0, 0), (1, 1), (1, 1), (17, 17), (1024, 1024), (0.25, 0.25)]
    rows = []
    lines = source.splitlines(keepends=True)
    for n in range(1, len(lines) + 1):
        prefix = ''.join(lines[:n])
        assert NUMERIC['cpython'](prefix, {}) == (missing, {})
        expected_bits = f'[{(bits(0.25), bits(0.25))}]' if n == len(values) else '[]'
        guards = [f'#guard floatPairs pythonSource == some {expected_bits}', '#guard powerPrefixParity pythonSource',
                  f'#guard ordinaryArguments pythonSource "{missing}" []',
                  NUMERIC['seeded']('Namespace.empty', missing, '[]', NUMERIC['receipts'](
                      HELPER, f'.error (.raised (.runtime (.nameError "{HELPER}")))'))]
        guards += ['#guard capturedPower pythonSource .builtin [] '
                   '(.error (.raised (.runtime (.nameError "___assertEqual")))) 0',
                   f'#guard capturedPower pythonSource .preamble [] (.ok ()) {n}']
        if n < len(values):
            guards.append(NUMERIC['literal_guard'](HELPER, values[:n]))
        for placement in ('builtin', 'preamble'):
            builtin = {'AssertionError': AssertionError}
            initial = {}
            (builtin if placement == 'builtin' else initial)[HELPER] = helper
            result, calls = reached(prefix, builtin, initial, helper)
            assert result == ('normal', initial) and calls == values[:n]
            assert all(type(actual) is type(expected) for pair, expected_pair in zip(calls, values, strict=False)
                       for actual, expected in zip(pair, expected_pair, strict=True))
            space = f'(initial "legacy_{placement}")'
            guards.append(NUMERIC['seeded'](space, 'normal', f'{space}.moduleGlobals',
                                           NUMERIC['receipts'](HELPER, '.ok .none', n)))
        check_power(prefix, paths, *guards)
        rows.append({'line': n, 'sha256': hashlib.sha256(prefix.encode()).hexdigest(),
                     'legacy_receipts': n, 'empty_and_ordinary': missing, 'float_bits': [bits(0.25)] * 2 if n == 6 else []})
    return {'sha256': SHA256, 'prefixes': rows}


def controls(paths):
    check, cpython = check_power, NUMERIC["cpython"]
    literal_guard, seeded, receipts = (NUMERIC[name] for name in ("literal_guard", "seeded", "receipts"))
    stock = {HELPER: assert_equal}
    expressions = ("(-3)**5", "(-3)**6", "-2**2", "2**3**2", "2**~(-3)",
                   "2**2048", "0**4096", "0**0")
    values = [eval(compile(expr, "<integer power>", "eval", optimize=0), {"__builtins__": {}})
              for expr in expressions]
    assert all(type(value) is int for value in values)
    source = "".join(f"{HELPER}({expr}, {value})\n" for expr, value in zip(expressions, values, strict=True))
    assert cpython(source, stock) == ("normal", {})
    check(source, paths, literal_guard(HELPER, [(value, value) for value in values]),
          seeded(STOCK, "normal", "[]", receipts(HELPER, ".ok .none", len(values))))

    source = f"keep = 7\n{HELPER} = None\n{HELPER}(2**3, missing_right)\ntail = 9\n"
    status = "NameError:missing_right"
    assert cpython(source, stock) == (status, {"keep": 7, HELPER: None})
    check(source, paths, seeded(STOCK, status, f'[("{HELPER}", .none), ("keep", .int 7)]',
                                receipts(HELPER, '.error (.raised (.runtime (.nameError "missing_right")))')),
          f'#guard ordinaryArguments pythonSource "{status}" '
          f'[("{HELPER}", some .none), ("keep", some (.int 7)), ("tail", none)]')

    source = "keep = 7\nif (-2)**3 != -8: raise Exception('power')\ntail = 9\n"
    assert cpython(source, {}) == ("normal", {"keep": 7, "tail": 9})
    check(source, paths, seeded("Namespace.empty", "normal", '[("tail", .int 9), ("keep", .int 7)]', "[]"),
          '#guard ordinaryArguments pythonSource "normal" [("keep", some (.int 7)), ("tail", some (.int 9))]')

    expressions = ('(-2)**-3', '(-2)**-4', '(-1)**-63', '64**-64', '(1+1)**(-1-2)')
    exact = [eval(expr, {'__builtins__': {}}) for expr in expressions]
    assert all(type(value) is float for value in exact)
    source = ''.join(f'{HELPER}({expr}, {value!r})\n' for expr, value in zip(expressions, exact, strict=True))
    assert cpython(source, stock) == ('normal', {})
    expected = [(bits(value), bits(value)) for value in exact]
    check_power(source, paths, f'#guard floatPairs pythonSource == some {expected}',
                seeded(STOCK, 'normal', '[]', receipts(HELPER, '.ok .none', len(exact))),
                '#guard powerPrefixParity pythonSource')

    source = f'keep = 7\n{HELPER} = None\n{HELPER}((-2)**-3, missing_right)\ntail = 9\n'
    assert cpython(source, stock) == ('NameError:missing_right', {'keep': 7, HELPER: None})
    check_power(source, paths, '#guard powerPrefixParity pythonSource',
                '#guard ordinaryArguments pythonSource "NameError:missing_right" '
                '[("keep", some (.int 7)), ("___assertEqual", some .none), ("tail", none)]',
                seeded(STOCK, 'NameError:missing_right', '[("___assertEqual", .none), ("keep", .int 7)]', '[]'))

    for source in ('x = 2\n___assertEqual(x**-2, 0.25)\n',
                   'def f(): return 2\n___assertEqual(f()**-2, 0.25)\n'):
        assert cpython(source, stock)[0] == 'normal'
        check(source, paths, NUMERIC['REJECTED'])
    check_power('___assertEqual(2**-2, 0.25)\n', paths,
                '#guard capturedPower pythonSource .builtin [] (.error (.raised (.runtime (.nameError "___assertEqual")))) 0',
                '#guard capturedPower pythonSource .builtin [(Core.Closure.Class.attributeKey "___assertEqual", .atom (.int 7))] (.error (.raised (.runtime .notCallable))) 1',
                '#guard capturedPower pythonSource .preamble [(Core.Closure.Class.attributeKey "___assertEqual", .atom (.int 7))] (.ok ()) 1')
    check_power('___assertEqual((-1)**-2, captured_right)\n', paths,
                '#guard capturedPower pythonSource .preamble [] (.error (.raised (.runtime (.nameError "captured_right")))) 0',
                '#guard capturedPower pythonSource .preamble [(Core.Closure.Class.attributeKey "captured_right", .atom (.int 1))] (.ok ()) 1')

    for expr in ("2**2049", "0**4097", "2**-65", "128**-1", "3**-1", "2.0**-1", "2.0**2"):
        source = f"{HELPER}({expr}, {expr})\n"
        assert cpython(source, stock) == ("normal", {})
        check(source, paths, NUMERIC["REJECTED"])
    for expr, expected in (("0**-1", ZeroDivisionError), ("(1 << 2000)**-1", OverflowError)):
        source = f"keep = 7\n{HELPER}({expr}, missing_right)\ntail = 9\n"
        namespace = {"__builtins__": stock}
        try:
            exec(compile(source, "<numeric error order>", "exec", optimize=0), namespace)
        except expected as error:
            assert type(error) is expected and namespace == {"__builtins__": stock, "keep": 7}
        else:
            raise AssertionError(f"CPython completed {expr}")
        check(source, paths, NUMERIC["REJECTED"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5), sys.version
    revision = subprocess.check_output(["git", "-C", str(args.upstream), "rev-parse", "HEAD"], text=True).strip()
    assert revision == NUMERIC["SUITE"]["UPSTREAM_REVISION"], revision
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "Fixture.py"
        paths = source, source.with_suffix(".lean")
        pin = replay(args.upstream, paths)
        controls(paths)
    print(json.dumps({"cpython": "3.13.5", "upstream": revision, "test_pow.py": pin, "controls": "passed"}))
