#!/usr/bin/env python3
"""Compare lazy returned-callee assertion messages with CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

LEAN = r'''
open Core.Closure (Heap Value RuntimeError ExceptionInstance)
open Core.Closure.Executor (Event)

private def scalarArg : Core.Module.Value → Json
  | .int n => toJson ("int", toJson n)
  | .bool b => toJson ("bool", toJson b)
  | .none => toJson ("NoneType", Json.null)

private def assertionArgs (session : Core.Module.Functions.Session) (value : ExceptionInstance) : Json :=
  let args := match value with
    | .empty .assertionError => toJson ([] : List Json)
    | .assertionScalar value => toJson [scalarArg value]
    | .message .assertionError value => toJson [("str", text value)]
    | .assertionDictionary object =>
      let same := fun name => match session.globals name with
        | some (.dictionary current) => decide (current = object)
        | _ => false
      toJson [("dict", same "payload" && same "saved")]
    | _ => Json.null
  Json.mkObj [("kind", toJson ("AssertionError" : String)), ("args", args),
    ("text", toJson (value.stockStr?.map text))]

private def diagnostic (session : Core.Module.Functions.Session) : Completion → Json
  | .normal => Json.null
  | .assertionError => assertionArgs session (.empty .assertionError)
  | .raised (.raisedInstance value) =>
    if value.classify == .assertionError then assertionArgs session value else runtimeView (.raisedInstance value)
  | .raised error => runtimeView error
  | fault => toJson (reprStr fault)

private def summarize (name : String) (source : Source.Module) : IO Unit := do
  let row ← match compile source with
    | .error reason => pure (Json.mkObj [("rejected", toJson (reprStr reason))])
    | .ok compiled => do
      let (events, state) := runPrefix compiled.table 4096 (.ready (Seeded.callbackSession .empty .empty) compiled.instructions)
      let .finished session completion := state | throw (IO.userError "prefix exhausted")
      let seeded := Seeded.run .empty compiled
      let seededSession := Seeded.callbackSession seeded.residual seeded.heap
      let cutoff := Seeded.run .empty compiled .empty 0
      let seededError := match seeded.completion with
        | .ok () => Json.null
        | .error (.raised (.runtime error)) => diagnostic seededSession (.raised error)
        | .error (.raised (.assertionError .empty)) => assertionArgs seededSession (.empty .assertionError)
        | .error failure => toJson (reprStr failure)
      let entered := events.filterMap fun
        | .enter (.function function) => some function.code.key
        | _ => none
      let conditions := Json.mkObj [("error", diagnostic session completion), ("entries", toJson entered),
        ("bindings", bindings session.globals), ("heap", reachedHeap session.heap),
        ("seeded_error", seededError), ("seeded_heap", reachedHeap seeded.heap),
        ("seeded_bindings", bindings seededSession.globals),
        ("seeded_calls", toJson (seeded.calls.map fun call => (call.callee, call.observation.result.isOk))),
        ("seeded_returns", toJson (seeded.calls.map fun call => reprStr call.observation.result)),
        ("seeded_zero", toJson (reprStr cutoff.completion, cutoff.heap.next, cutoff.calls.length))]
      pure conditions
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson name), ("data", row)]).compress)
'''

FACTORY = '''marker = 0
def test():
 global marker
 marker = marker + 1
 needle = 6
 def result():
  global marker
  marker = marker + 2
  return needle
 return result

def why():
 global marker
 marker = marker + 4
 weight = 8
 def reason():
  global marker
  marker = marker + weight
  return payload
 return reason
'''


def stock(source):
    scope, calls = {}, []

    def observe(frame, event, _):
        if event == 'call' and frame.f_code.co_filename == '<peer>':
            calls.append(frame.f_code.co_name)

    sys.setprofile(observe)
    try:
        exec(compile(source, '<peer>', 'exec'), scope)
        error = None
    except AssertionError as exc:
        args = []
        for value in exc.args:
            kind = type(value).__name__
            if kind == 'dict':
                args.append([kind, value is scope['payload'] is scope['saved']])
            elif kind == 'function':
                args.append([kind, value is scope['test']])
            else:
                args.append([kind, value])
        if 'payload' in scope and exc.args:
            assert exc.args[0] is scope['payload']
        error = dict(kind='AssertionError', args=args,
                     text=None if args and args[0][0] in ('dict', 'function') else str(exc))
    except Exception as exc:
        error = [type(exc).__name__, str(exc)]
    finally:
        sys.setprofile(None)
    return dict(error=error, calls=calls[1:], bindings={name: scope.get(name) for name in ('x', 'marker', 'after')})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5), sys.version
    repo = Path(__file__).resolve().parents[1]
    peer = runpy.run_path(str(repo / 'scripts/check-python-chained-assertion.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-call-comparison.py'))['LEAN']
    diagnostics = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))['emit']
    pin = (args.corpus / peer['PIN']).read_bytes()
    assert hashlib.sha256(pin).hexdigest() == peer['PREFIXES'][8]
    cases = {}
    for line, digest in peer['PREFIXES'].items():
        prefix = b''.join(pin.splitlines(keepends=True)[:line])
        assert hashlib.sha256(prefix).hexdigest() == digest, line
        cases[f'pin_{line}'] = prefix.decode()
    prefix = cases['pin_7']
    false = 'assert test()() == 7, why()()\nafter = 9\n'
    true = 'assert test()() == 6, why()()\nafter = 9\n'
    cases.update({
        'pin_false_control': cases['pin_8'].replace('== 6', '== 7'),
        'skip_missing': FACTORY + true.replace('why()', 'missing()'),
        'skip_live_message': FACTORY + 'payload = 25\n' + true,
        'skip_unknown_shape': FACTORY + 'def opaque(): return 17\nwhy = opaque\n' + true,
        'false_missing_message': FACTORY + false.replace('why()', 'missing()'),
        'false_bad_factory': FACTORY + 'why = 7\n' + false,
        'false_noncallable_result': FACTORY.replace('return reason', 'return 7') + false,
        'false_missing_result_read': FACTORY + false,
        'false_factory_error': FACTORY.replace('return reason', 'return absent') + false,
        'condition_factory_error': FACTORY.replace('return result', 'return absent') + false,
        'condition_factory_reached_error': FACTORY.replace('needle = 6', 'needle = absent') + false,
        'message_factory_reached_error': FACTORY.replace('weight = 8', 'weight = absent') + false,
        'message_returned_arity': FACTORY.replace('def reason():', 'def reason(arg):') + false,
        'condition_result_error': FACTORY.replace('return needle', 'return absent') + false,
        'condition_compare_fault': FACTORY.replace('return needle', 'return test') + 'payload = False\n' + false,
        'message_result_fault': ('def relay(value): return value\nf = relay(3 / 2)\n' +
                                 FACTORY.replace('return payload', 'return weight + f') + false),
        'unsupported_payload': FACTORY.replace('return payload', 'return test') + false,
        'no_argument': FACTORY + 'assert test()() == 7\nafter = 9\n',
        'plain_no_argument': 'marker = 0\nassert False\nafter = 9\n',
        'borrow_does_not_publish': FACTORY.replace('def test():\n global marker', 'def test():\n global marker, c')
            .replace(' return result', ' c = result\n return result') +
            'assert test()() == 6, missing()()\nassert c() == 6\nafter = 9\n',
        'literal_call_message_refused': FACTORY + 'assert test()() == 6, why()\n',
        'literal_text_message_refused': FACTORY + 'assert test()() == 6, "unused"\n',
        'nonliteral_rhs_refused': FACTORY + 'assert test()() == marker, why()()\n',
        'message_args_refused': FACTORY + 'assert test()() == 6, why()(0)\n',
        'protected_refused': FACTORY + 'try:\n assert test()() == 6, why()()\nexcept TypeError:\n pass\n',
    })
    for name, value in [('integer', '88888888'), ('bool', 'False'), ('none', 'None'), ('text', '"actual"'),
                        ('dict', '{"retained": 9}')]:
        cases[f'payload_{name}'] = FACTORY + f'payload = {value}\nsaved = payload\n' + false
    cases['live_message_factory'] = (
        'def wrong(): return 7\nwhy = wrong\n' + FACTORY.replace('def why():', 'def actual():').replace(
            'global marker\n  marker = marker + 2', 'global marker, why\n  marker = marker + 2\n  why = actual').replace(
            'global marker\n marker = marker + 4', 'global marker, why\n marker = marker + 4\n why = wrong') +
        'payload = 25\n' + false
    )
    snippets = []
    for i, (name, source) in enumerate(cases.items()):
        _, fence, block = emitter(ast.parse(source), source).partition('public def pythonSource')
        assert fence
        snippets.append(f'section\nopen Source\nprivate def source{i}' +
                        block.replace(' : Module ', ' : Source.Module ', 1) + f'\n#eval summarize "{name}" source{i}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + diagnostics + common + LEAN, snippets)
    assert rows.keys() == cases.keys()
    rejected = {name for name in cases if name.endswith('_refused')}
    refs = {name: stock(source) for name, source in cases.items() if name not in rejected}
    for name, row in rows.items():
        if name in rejected:
            assert 'rejected' in row, (name, row)
            continue
        assert 'rejected' not in row, (name, row)
        if name == 'unsupported_payload':
            assert refs[name]['error'] == dict(kind='AssertionError', args=[['function', True]], text=None)
            assert row['error'].endswith('.unsupportedAssertionMessage)'), row
            assert row['bindings']['marker'] == 15 and row['bindings']['after'] is None
        else:
            expected = refs[name]
            error = expected['error']
            if name in ('false_bad_factory', 'false_noncallable_result'):
                assert error == ['TypeError', "'int' object is not callable"]
                error = 'Silmaril.Languages.Python.Core.Closure.RuntimeError.notCallable'
            elif name == 'message_returned_arity':
                assert error == ['TypeError', "why.<locals>.reason() missing 1 required positional argument: 'arg'"]
                error = 'Silmaril.Languages.Python.Core.Closure.RuntimeError.positionalArity 1 0'
            elif name in ('condition_compare_fault', 'message_result_fault'):
                fault = 'unsupportedEqualityOperands' if name.startswith('condition') else 'unsupportedFloatOperand'
                assert row['error'].endswith(f'.{fault})'), row
                if name.startswith('condition'):
                    assert row['bindings']['marker'] == 3 and row['bindings']['after'] is None
            else:
                assert len(row['entries']) == len(expected['calls']), (name, row, expected)
            if name not in ('condition_compare_fault', 'message_result_fault'):
                assert row['error'] == error, (name, row, expected)
            if name != 'condition_compare_fault':
                for key, value in expected['bindings'].items():
                    assert row['bindings'][key] == value, (name, key, row, expected)
        factory, returned = ['test', True], ['test()', True]
        message, actual = ['why', True], ['why()', True]
        out_of_profile = {'no_argument': (0, []), 'condition_factory_error': (0, [['test', False]]),
                          'false_factory_error': (3, [factory, returned, ['why', False]]),
                          'false_noncallable_result': (3, [factory, returned, ['why', False]]),
                          'borrow_does_not_publish': (3, [factory, returned, ['c', False]])}
        if name in out_of_profile:
            marker, receipts = out_of_profile[name]
            assert row['seeded_error'].endswith('.unsupported'), (name, row)
            assert row['seeded_bindings']['marker'] == marker and row['seeded_bindings']['after'] is None
            assert row['seeded_calls'] == receipts, (name, row)
            if marker == 0:
                assert row['seeded_heap'] == [], row
            else:
                assert row['seeded_heap'] == [6, {'tuple': [0]}], row
            continue
        special = {
            'plain_no_argument': [],
            'condition_factory_reached_error': [['test', False]],
            'condition_result_error': [factory, ['test()', False]],
            'condition_compare_fault': [factory, returned],
            'false_missing_message': [factory, returned, ['missing', False]],
            'false_bad_factory': [factory, returned, ['why', False]],
            'false_missing_result_read': [factory, returned, message, ['why()', False]],
            'message_returned_arity': [factory, returned, message, ['why()', False]],
            'message_factory_reached_error': [factory, returned, ['why', False]],
            'message_result_fault': [['relay', True], factory, returned, message],
            'live_message_factory': [factory, returned, message, actual],
        }
        if name.startswith('pin_'):
            receipts = [['a', True], ['a()', True]] * (2 if name == 'pin_false_control' else int(name == 'pin_8'))
        elif name.startswith('skip_'):
            receipts = [factory, returned]
        else:
            receipts = special.get(name, [factory, returned, message, actual])
        assert row['seeded_calls'] == receipts, (name, row)
        if name in ('condition_compare_fault', 'message_result_fault', 'unsupported_payload'):
            fault = {'condition_compare_fault': 'unsupportedEqualityOperands',
                     'message_result_fault': 'unsupportedFloatOperand',
                     'unsupported_payload': 'unsupportedAssertionMessage'}[name]
            assert row['seeded_error'].endswith(f'.{fault})'), (name, row)
        else:
            assert row['seeded_error'] == row['error'], (name, row)
        assert row['seeded_heap'] == row['heap'] and row['seeded_bindings'] == row['bindings'], (name, row)
    true_entries = rows['pin_8']['entries']
    assert len(true_entries) == 2 and true_entries[0] != true_entries[1]
    assert rows['pin_false_control']['entries'] == true_entries * 2
    assert rows['pin_8']['heap'] == [6, {'tuple': [0]}]
    pin_returns = rows['pin_8']['seeded_returns']
    assert 'captures := #v[{ address := 0 }]' in pin_returns[0] and 'closureTuple := some { address := 1 }' in pin_returns[0]
    assert pin_returns[1].endswith('.int 6)')
    zero, (allocations, receipts) = rows['pin_8']['seeded_zero']
    assert zero.endswith('.directCallFuelExhausted)') and allocations == receipts == 0
    assert rows['pin_false_control']['heap'] == [6, {'tuple': [0]}, 6, {'tuple': [2]}]
    assert rows['payload_none']['error']['args'] == [['NoneType', None]] and rows['no_argument']['error']['args'] == []
    assert rows['payload_none']['seeded_error']['args'] == [['NoneType', None]]
    assert rows['plain_no_argument']['seeded_error']['args'] == []
    assert rows['borrow_does_not_publish']['seeded_bindings']['c'] == 'function'
    assert rows['payload_dict']['error']['args'] == [['dict', True]]
    assert rows['payload_integer']['heap'] == rows['live_message_factory']['heap'] == [6, {'tuple': [0]}, 8, {'tuple': [2]}]
    assert rows['false_missing_result_read']['heap'] == rows['payload_integer']['heap']
    assert rows['message_result_fault']['heap'] == rows['payload_integer']['heap']
    args.output.write_text(json.dumps(dict(pin=peer['PIN'], prefixes=peer['PREFIXES'], lean=rows, cpython=refs), indent=2) + '\n')
    print(f'passed: {len(cases)} lazy chained message differentials, refusals and exact prefixes')


if __name__ == '__main__':
    main()
