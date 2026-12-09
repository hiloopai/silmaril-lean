# SPDX-License-Identifier: MIT
"""Check call-result assertions, the Seeded factory, and escaped module operands."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys
import types

PIN = 'original/k-python/programs/testfunctions8.py'
PREFIXES = {
    1: '245138a9a875ff94288fffaf8e3d5364e610be2d2606019f7b3c7e897d75dd2e',
    6: '6dd5c7f8e6c686e35ff6dd9f38a53d6eefe3e3ad9da20dd5b6b37c5398a7276a',
    7: 'c011c390ed18bb417fbf9262763977243f3fbac1ce623314aa29ea6fa6ac7e9b',
    8: '2291914a2f0c4f8a8a28151fe16b117b3d1bb54264c696dccdc5e0bd537468f6',
    9: '750b8ea48104a011c6deded2d29d1d3421f868dd77981588c071375ade5bf862',
    10: '2131896658f1580d98c35f0a74c052baacaee285cbb1080e4186511c427837c6',
    11: 'b2afc8e04acbf8e23975fba209d49855768ee74d680b3e6a79723e95303b3ad3',
    12: 'af71d2be68c19305fb779474a7e42f63d04690877a4fbe494937cafcd1614a69',
}
NAMES = ('x', 'h', 'c', 'marker', 'after', 'seen')
LEAN = r'''
open Core.Closure (Heap Value)

private def describe (value : Value) : Json :=
  match value with
  | .function _ => toJson ("function" : String)
  | .int n => toJson n
  | .bool b => toJson b
  | _ => toJson ("outside observations" : String)

private def bindings (lookup : String → Option Value) : Json :=
  Json.mkObj (["x", "h", "c", "marker", "after", "seen"].map fun name =>
    (name, (lookup name).elim Json.null describe))

private def functionObservations (lookup : String → Option Value) : Json :=
  let descriptor : Option Value → Json
    | some (.function fn) => Json.mkObj [("code", toJson fn.code.key),
        ("captures", toJson (fn.captures.toList.map Core.Closure.CellId.address)),
        ("tuple", toJson (fn.closureTuple.map Core.Closure.CellId.address))]
    | _ => Json.null
  Json.mkObj [("c", descriptor (lookup "c")), ("seen", descriptor (lookup "seen"))]

private def reachedHeap (heap : Heap) : Json :=
  toJson ((List.range heap.next).map fun address =>
    match heap.lookup ⟨address⟩ with
    | some (some (.closureTupleData cells)) => Json.mkObj [("tuple", toJson (cells.map Core.Closure.CellId.address))]
    | some (some payload) => describe payload
    | some none => toJson ("empty" : String)
    | none => toJson ("missing" : String))

private def ordinary {source : Source.Module} (compiled : Compiled source)
    (space : Core.Module.SeededCall.Namespace) : IO Json := do
  let (_, state) := runPrefix compiled.table 4096 (.ready (Seeded.callbackSession space .empty) compiled.instructions)
  let .finished reached completed := state | throw (IO.userError "ordinary prefix exhausted")
  let error := match completed with
    | .normal => Json.null
    | .raised error => runtimeView error
    | .assertionError => errorView (.empty .assertionError)
    | fault => toJson (reprStr fault)
  return Json.mkObj [("bindings", bindings reached.globals), ("error", error), ("heap", reachedHeap reached.heap),
    ("functions", functionObservations reached.globals)]

private def observe (label : String) (source : Source.Module) : IO Unit := do
  let data : Json ← match compile source with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let space := if label == "returned_callable_with_helper" then Seeded.legacySeed .builtin else .empty
      let ran ← ordinary compiled space
      let seeded := Seeded.run space compiled
      let lookup := fun name => (seeded.residual.lookupGlobal name).bind Seeded.ordinaryValue?
      let error := match seeded.completion with
        | .ok () => Json.null
        | .error (.raised (.runtime error)) => runtimeView error
        | .error (.raised error) => error.handlerInstance?.elim (toJson (reprStr error)) errorView
        | .error fault => toJson (reprStr fault)
      pure (Json.mkObj [("ordinary", ran), ("seeded_error", error), ("seeded_bindings", bindings lookup),
        ("seeded_functions", functionObservations lookup), ("seeded_heap", reachedHeap seeded.heap),
        ("seeded_calls", toJson (seeded.calls.map fun call => (call.callee, call.observation.result.isOk)))])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", data)]).compress)
'''


def stock(source, helper=False):
    def equal(left, right):
        assert type(left) is type(right) is int and left == right

    env = {'___assertEqual': equal} if helper else {}
    try:
        exec(compile(source, '<call equality>', 'exec', optimize=0), env)
    except (NameError, TypeError, AssertionError, UnboundLocalError) as error:
        result = [type(error).__name__, str(error)]
    else:
        result = None
    seen = env.get('seen')
    return dict(error=result, bindings={k: 'function' if isinstance(env.get(k), types.FunctionType) else env.get(k)
                                        for k in NAMES},
                same_function=seen is not None and seen is env.get('c'),
                captures=[cell.cell_contents for cell in seen.__closure__] if seen else [])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    prefixes = {n: b''.join(raw.splitlines(keepends=True)[:n]) for n in PREFIXES}
    assert raw == prefixes[12]
    assert {n: hashlib.sha256(data).hexdigest() for n, data in prefixes.items()} == PREFIXES
    cases = {f'pin_{n}': p.decode('ascii') for n, p in prefixes.items()}
    effects = ('marker = 0\nc = 17\ndef h():\n global seen\n y = 2\n def b():\n  global marker\n'
               '  marker = marker + 1\n  return %s\n seen = b\n assert b() == 2\n return b\nc = h()\nafter = 9\n')
    escape = ('marker = 0\ndef h():\n global seen\n y = 2\n def b():\n  global marker\n'
              '  marker = marker + 1\n  return %s\n seen = b\n return b\nc = h()\n')
    cases.update({
        'escaped_assert_once': escape % 'y + marker' + 'assert c() == 3\nafter = 9\n',
        'escaped_failed_assertion': escape % 'y' + 'assert c() == False\nafter = 9\n',
        'escaped_call_error': escape % 'y + missing' + 'assert c() == False\nafter = 9\n',
        'escaped_saved_alias': escape % 'y' + 'saved = c\nc = 4\nassert saved() == 2\nafter = 9\n',
        'escaped_rebound_published': escape % 'y' + 'def c(): return 7\nassert c() == 7\nafter = 9\n',
        'escaped_rebound_noncallable': escape % 'y' + 'c = 4\nassert c() == 2\nafter = 9\n',
        'escaped_missing_callee': escape % 'y' + 'assert missing() == False\nafter = 9\n',
        'escaped_call_fault': 'def relay(value): return value\nf = relay(3 / 2)\n' + escape % 'y + f' +
                              'assert c() == 2\nafter = 9\n',
        'escaped_refuse_nonnullary': (escape % 'y').replace('def b():', 'def b(arg):') + 'assert c(0) == 2\n',
        'escaped_refuse_conjunction': escape % 'y' + 'assert c() and True\n',
        'escaped_refuse_protected': escape % 'y' + 'try:\n assert c() == 2\nexcept AssertionError:\n marker = 10\n',
        'escaped_refuse_text': escape % 'y' + 'assert c() == "text"\n',
        'capture_and_one_call': effects % 'y',
        'returned_callable_with_helper': effects % 'y' + '___assertEqual(c(), 2)\n',
        'saved_factory_alias': (effects % 'y').replace('c = h()\n', 'saved = h\nh = 42\nc = saved()\n'),
        'missing_factory_before_input': (effects % 'y').replace('c = h()\n', 'c = missing(operand)\n'),
        'missing_input_before_dispatch': (effects % 'y').replace('c = h()\n', 'c = h(operand)\n'),
        'same_spelled_non_factory': (effects % 'y').replace('c = h()\n', 'def h():\n def b(): return 2\n assert b() == 2\n return 5\nc = h()\n'),
        'reached_write_before_assertion': (effects % 'y').replace('b() == 2', 'b() == False'),
        'callee_error_before_comparison': effects % 'y + missing',
        'boolean_int_equality': 'def h():\n def b(): return 0\n assert b() == False\n return b\nc = h()\n',
        'global_callable_rebind': 'def b(): return 1\ndef a(): return 0\ndef h():\n assert b() == False\n'
                                 ' return 7\nb = a\nc = h()\n',
        'saved_local_alias': 'def h():\n def b(): return 0\n f = b\n b = 7\n assert f() == False\n return f\nc = h()\n',
        'rebound_noncallable': 'def h():\n def b(): return 0\n b = 7\n assert b() == False\nc = 17\nc = h()\nafter = 9\n',
        'missing_global_callee': 'def h():\n assert missing() == False\nc = 17\nc = h()\nafter = 9\n',
        'refuse_message': 'def h():\n def b(): return 0\n assert b() == False, "message"\nh()\n',
        'refuse_formal_callee': 'def h(seed): assert seed() == 5\n',
        'refuse_nonnullary': 'def h():\n def b(x): return x\n assert b(0) == False\nh()\n',
        'refuse_right_call': 'def h():\n def b(): return 0\n assert False == b()\nh()\n',
        'refuse_non_numeric_literal': 'def h():\n def b(): return 0\n assert b() == "text"\nh()\n',
        'refuse_chain': 'def h():\n def b(): return 0\n assert b() == False == 0\nh()\n',
        'refuse_dynamic_comparison': 'def a(): return 0\ndef h():\n def b(): return a\n assert b() == 2\n return b\nc = h()\n',
    })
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
    reference = {label: stock(source, label == 'returned_callable_with_helper') for label, source in cases.items()}
    captured = {'capture_and_one_call', 'reached_write_before_assertion', 'callee_error_before_comparison',
                'saved_factory_alias', 'returned_callable_with_helper'}
    escaped = {'escaped_assert_once', 'escaped_failed_assertion', 'escaped_call_error', 'escaped_saved_alias',
               'escaped_rebound_published', 'escaped_missing_callee'}
    checked_factory = captured | escaped | {'boolean_int_equality', 'missing_factory_before_input', 'missing_input_before_dispatch'}
    for label, row in rows.items():
        expected = reference[label]
        if label.startswith('refuse_') and label != 'refuse_dynamic_comparison':
            reason = 'bodyShape' if label == 'refuse_message' else 'expressionShape'
            assert row['rejected'].endswith(f'.{reason}))'), (label, row)
            continue
        if label == 'escaped_refuse_nonnullary':
            assert expected['error'] is None and row['rejected'].endswith('.expressionProfile))'), row
            continue
        result = row['ordinary']
        if label == 'refuse_dynamic_comparison':
            assert expected['error'] == ['AssertionError', '']
            assert result['error'].endswith('.unsupportedEqualityOperands)'), row
            assert row['seeded_error'].endswith('.unsupportedEqualityOperands)'), row
            assert row['seeded_bindings'] == expected['bindings'] and row['seeded_calls'] == [], row
            continue
        if label == 'escaped_call_fault':
            assert expected['error'] == ['AssertionError', ''] and expected['bindings']['marker'] == 1
            assert result['error'].endswith('.unsupportedFloatOperand)'), row
            assert row['seeded_error'].endswith('.unsupportedFloatOperand)'), row
            assert row['seeded_bindings'] == result['bindings'] == expected['bindings'], row
            assert row['seeded_heap'] == result['heap'] == [2, {'tuple': [0]}], row
            assert row['seeded_calls'] == [['relay', True], ['h', True]], row
            continue
        error = expected['error']
        if label in ('rebound_noncallable', 'escaped_rebound_noncallable'):
            assert error == ['TypeError', "'int' object is not callable"]
            error = 'Silmaril.Languages.Python.Core.Closure.RuntimeError.notCallable'
        assert result['error'] == error and result['bindings'] == expected['bindings'], (label, row, expected)
        expected_heap = [2, {'tuple': [0]}] if label in captured or label.startswith('escaped_') else []
        assert result['heap'] == expected_heap, (label, row)
        if label in checked_factory or label.startswith('pin_'):
            assert row['seeded_error'] == expected['error'] and row['seeded_bindings'] == expected['bindings'], row
            assert row['seeded_heap'] == expected_heap and row['seeded_functions'] == result['functions'], row
        if label in captured or label in escaped:
            functions = row['seeded_functions']
            assert expected['captures'] == [2] and functions['seen']['captures'] == [0] and functions['seen']['tuple'] == 1
            assert (functions['c'] == functions['seen']) is expected['same_function'], row
        if label.startswith('escaped_refuse_'):
            assert row['seeded_error'].endswith('.unsupported'), row
            assert row['seeded_bindings']['marker'] == 0 and row['seeded_heap'] == expected_heap, row
            assert row['seeded_calls'] == [['h', True], ['c', False]], row
        if label == 'escaped_rebound_noncallable':
            assert row['seeded_error'] == error, row
            assert row['seeded_bindings'] == expected['bindings'], row
            assert row['seeded_heap'] == expected_heap and row['seeded_calls'] == [['h', True], ['c', False]], row
        if label in ('pin_9', 'pin_10', 'pin_11', 'pin_12'):
            count = {9: 0, 10: 1, 11: 1, 12: 2}[int(label.split('_')[1])]
            assert row['seeded_calls'] == [['h', True]] + [['c', True]] * count, row
        if label in ('global_callable_rebind', 'saved_local_alias', 'rebound_noncallable',
                     'missing_global_callee', 'same_spelled_non_factory'):
            assert row['seeded_error'].endswith('.unsupported') and row['seeded_calls'] == [['h', False]], row
            assert row['seeded_bindings']['c'] == (17 if 'c = 17' in cases[label] else None), row
            assert row['seeded_heap'] == [], row
    assert rows['returned_callable_with_helper']['seeded_calls'] == [['h', True], ['c', True], ['___assertEqual', True]]
    for label, callee, success in [('escaped_assert_once', 'c', True), ('escaped_failed_assertion', 'c', True),
                                   ('escaped_call_error', 'c', False), ('escaped_saved_alias', 'saved', True),
                                   ('escaped_rebound_published', 'c', True), ('escaped_missing_callee', 'missing', False)]:
        assert rows[label]['seeded_calls'] == [['h', True], [callee, success]], rows[label]
    assert reference['pin_12']['error'] is None
    args.output.write_text(json.dumps(dict(pin=PIN, prefixes=PREFIXES, lean=rows, stock=reference), indent=2) + '\n')
    print(f'passed: {len(cases)} call-result equality, reached-effect, refusal, and exact prefix checks')


if __name__ == '__main__':
    main()
