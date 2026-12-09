# SPDX-License-Identifier: MIT
"""Check the pinned singleton-None factory and bounded compiler/runner controls."""
import argparse
import ast
import builtins
import hashlib
import json
from pathlib import Path
import runpy
import sys
import types

PIN = 'original/lambda-py/python-reference/scope/lambda3.py'
SHA = '09f22efd6315699efa72133e67a35340cb7385c2d8b99dbc665400ba6d65dc37'
PREFIXES = {2: '89d11fbae535b8c9ab41a0a927173383b0426830d10708c377e1b66a1d76ce62',
            3: '0332f2a680f00794ccca05c59cb4be9bcf2a2fbb1716db50cfb87d0a4b617b05'}
NAMES = ('f3', 'inc', 'global_x', 'marker', 'after')
LEAN = r'''
open Core.Closure (Heap Value RuntimeError)

private def summary (heap : Heap) : Value → Json
  | .function fn => match fn.captures.toList with
    | [] => toJson ("function" : String)
    | [id] => match heap.lookup id with
      | some (some .none) => toJson ("function capturing None" : String)
      | _ => toJson ("other capture" : String)
    | _ => toJson ("other captures" : String)
  | .int n => toJson n
  | _ => toJson ("outside observations" : String)

private def bindings (heap : Heap) (lookup : String → Option Value) : Json :=
  Json.mkObj (["f3", "inc", "global_x", "marker", "after"].map fun name =>
    (name, (lookup name).elim Json.null (summary heap)))

private def ordinary {source : Source.Module} (compiled : Compiled source) (space : Core.Module.SeededCall.Namespace) : IO Json := do
  let (_, state) := runPrefix compiled.table 4096 (.ready (Seeded.callbackSession space .empty) compiled.instructions)
  let .finished reached completed := state | throw (IO.userError "ordinary prefix exhausted")
  let error := match completed with
    | .normal => Json.null
    | .raised error => runtimeView error
    | .assertionError => errorView (.empty .assertionError)
    | fault => toJson (reprStr fault)
  return Json.mkObj [("bindings", bindings reached.heap reached.globals), ("error", error), ("cells", toJson reached.heap.next)]

private def seeded {source : Source.Module} (compiled : Compiled source) (space : Core.Module.SeededCall.Namespace) : Json :=
  let observed := Seeded.run space compiled
  let error := match observed.completion with
    | .ok () => Json.null
    | .error (.raised (.runtime error)) => runtimeView error
    | .error (.raised error) => error.handlerInstance?.elim (toJson (reprStr error)) errorView
    | .error fault => toJson (reprStr fault)
  let lookup := fun name => (observed.residual.lookupGlobal name).bind Seeded.ordinaryValue?
  let calls := observed.calls.map fun event => (event.callee, event.observation.result.isOk, event.observation.caught.isSome)
  Json.mkObj [("bindings", bindings observed.heap lookup), ("error", error), ("cells", toJson observed.heap.next),
    ("calls", toJson calls)]

private def observe (label : String) (source : Source.Module) : IO Unit := do
  let data : Json ← match compile source with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let builtin := Seeded.legacySeed .builtin
      let preamble := Seeded.legacySeed .preamble
      let emptyRun ← ordinary compiled .empty
      let helperRun ← ordinary compiled builtin
      pure (Json.mkObj [("ordinary", emptyRun), ("ordinary_helpers", helperRun),
        ("empty", seeded compiled .empty), ("builtin", seeded compiled builtin), ("preamble", seeded compiled preamble)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", data)]).compress)
'''


def stock(source, profile):
    calls = []

    def equal(left, right):
        calls.append([left, right])
        assert type(left) is type(right) is int and left == right

    env = {}
    if profile in ('builtin', 'ordinary_helpers'):
        env['__builtins__'] = dict(vars(builtins), ___assertEqual=equal)
    elif profile == 'preamble':
        env['___assertEqual'] = equal
    try:
        exec(compile(source, '<None factory>', 'exec'), env)
    except (NameError, TypeError, AssertionError) as error:
        outcome = [type(error).__name__, str(error)]
    else:
        outcome = None

    def view(value):
        if type(value) is types.FunctionType:
            if value.__closure__ is None:
                return 'function'
            assert len(value.__closure__) == 1 and value.__closure__[0].cell_contents is None
            return 'function capturing None'
        return value

    return dict(error=outcome, bindings={name: view(env.get(name)) for name in NAMES}, helper_calls=calls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA
    prefixes = {end: b''.join(raw.splitlines(keepends=True)[:end]) for end in PREFIXES}
    assert {end: hashlib.sha256(data).hexdigest() for end, data in prefixes.items()} == PREFIXES
    pin2, pin3 = (prefixes[end].decode('ascii') for end in (2, 3))
    capture = 'def f3(x):\n def child(): return x\n return child\n'
    cases = {
        'pin_through_2': pin2, 'pin_through_3': pin3, 'pin_whole': raw.decode('ascii'),
        'global_read_after_rebinding': pin3 + 'global_x = 9\n___assertEqual(inc(2), 11)\n',
        'saved_factory_alias': pin2 + 'saved = f3\nf3 = 14\ninc = saved(None)\n___assertEqual(inc(2), 3)\n',
        'live_none_value_not_only_literal': pin2 + 'arg = None\ninc = f3(arg)\n___assertEqual(inc(2), 3)\n',
        'capture_actual_none': capture + 'inc = f3(None)\n',
        'missing_callee': 'inc = 17\ninc = missing(None)\nafter = 9\n',
        'rebound_nonfunction': pin2 + 'inc = 17\nf3 = 4\ninc = f3(None)\nafter = 9\n',
        'reached_global_before_error': capture.replace(' def child()', ' global marker\n marker = 7\n def child()').replace(
            ' return child\n', ' bad = missing\n return child\n') + 'inc = 17\ninc = f3(None)\nafter = 9\n',
        'nonfactory_not_adapted': 'def f3(x): return 5\ninc = 17\ninc = f3(None)\nafter = 9\n',
        'none_not_a_discard_operand': pin2 + 'f3(None)\n',
        'none_not_mixed_with_other_operands': 'def f3(x, y):\n def child(): return x\n return child\ninc = f3(None, 7)\n',
        'none_not_added_to_nested_argument': pin2 + '___assertEqual(f3(None), 3)\n',
    }
    repo = Path(__file__).resolve().parents[1]
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    snippets = []
    for i, (label, source) in enumerate(cases.items()):
        _, marker, code = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{i}' + code.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval observe "{label}" src{i}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + LEAN, snippets)
    assert rows.keys() == cases.keys()
    reference = {}
    for label, row in rows.items():
        if label.startswith('none_not_'):
            assert row['rejected'].endswith(('callOperand', 'argumentProfile')), (label, row)
            continue
        reference[label] = {}
        for profile, result in row.items():
            expected = stock(cases[label], profile)
            reference[label][profile] = expected
            if label == 'nonfactory_not_adapted' and profile in ('empty', 'builtin', 'preamble'):
                assert result['error'].endswith('.ModuleFailure.unsupported'), (profile, result)
                assert result['bindings']['inc'] == 17 and result['bindings']['after'] is None, result
                assert result['cells'] == 0
                continue
            error = expected['error']
            if label == 'rebound_nonfunction':
                assert error == ['TypeError', "'int' object is not callable"]
                error = 'Silmaril.Languages.Python.Core.Closure.RuntimeError.notCallable'
            assert result['error'] == error and result['bindings'] == expected['bindings'], (label, profile, result, expected)
            assert result['cells'] == (2 if label in ('capture_actual_none', 'reached_global_before_error') else 0), (label, result)
    assert rows['pin_whole']['ordinary']['error'] == ['NameError', "name '___assertEqual' is not defined"]
    assert rows['pin_whole']['empty']['calls'] == [['f3', [True, False]]]
    for placement in ('builtin', 'preamble'):
        assert reference['pin_whole'][placement]['helper_calls'] == [[3, 3]]
        assert rows['pin_whole'][placement]['calls'] == [['f3', [True, False]], ['inc', [True, False]],
                                                         ['___assertEqual', [True, False]]]
        assert rows['reached_global_before_error'][placement]['calls'] == [['f3', [False, False]]]
    args.output.write_text(json.dumps(dict(pin=PIN, sha=SHA, prefixes=PREFIXES, lean=rows, stock=reference), indent=2) + '\n')
    print(f'passed: {len(cases)} singleton-None factory, refusal, and exact prefix comparisons')


if __name__ == '__main__':
    main()
