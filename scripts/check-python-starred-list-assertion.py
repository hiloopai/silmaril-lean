#!/usr/bin/env python3
"""Check one live flat-list spread in Ordinary and Seeded against CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

PIN = 'original/k-python/programs/testfunctions1.py'
HASHES = {
    4: '2b9382393ed30294bc2202096ee28bab6ed90f9ebfab57543dfacf4734377265',
    5: 'ec047496825971103275d75aa44d6bfb445ba2f7a90f4b90364f15ada0535e60',
    6: '17fe010e8882d0e714e4fd93bedee0a3eb25539da75859bcf7fd756e86de641d',
    11: '17cdf3da141e9be1174da3a5d4068422a553d8df0aa8296c2b521f4a4d82aca4',
    19: 'a6e4325ac7dcb8d3b323149cef0a7a7b1a244d96c57f8a21a9dd9d69891dd8cc',
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    raw = (args.corpus / PIN).read_bytes()
    prefixes = {n: b''.join(raw.splitlines(keepends=True)[:n]) for n in HASHES}
    assert raw == prefixes[19]
    assert {n: hashlib.sha256(prefix).hexdigest() for n, prefix in prefixes.items()} == HASHES
    cases = {f'pin_{n}': prefix.decode() for n, prefix in prefixes.items()}
    body = 'marker = 0\ndef f(a, b):\n global marker\n marker = a * 10 + b\n'
    tail = 'assert f(*z) is None\nafter = 9\n'
    cases.update({
        'reached_order': body + 'z = [2, 7]\n' + tail,
        'mutated_alias': body + 'z = [1, 2]\nw = z\nw[1] = 9\n' + tail,
        'rebound_spread': body + 'z = [2, 7]\nz = [8, 3]\n' + tail,
        'live_callee_alias': body + 'old = f\ndef f(a,b): return 0\nz = [2,7]\n'
                            + tail.replace(' f(', ' old('),
        'live_callee_replacement': body + 'old = f\ndef f(a,b): return 0\nz = [2,7]\n' + tail,
        'none_from_formal': 'def f(a,b):\n global x\n x = a\n return b\nz=[True,None]\n' + tail,
        'empty': 'def f(): pass\nz=[]\n' + tail,
        'false_not_none': 'flag=False\ndef f(a): return flag\nz=[2]\n' + tail,
        'three_actuals': 'def f(a,b,c):\n global marker\n marker=a*100+b*10+c\nz=[2,7,3]\n' + tail,
        'seeded_four': 'def f(a,b,c,d): pass\nz=[2,7,3,1]\n' + tail,
        'seeded_saved': 'def f(a,b=4): pass\nz=[2,7]\n' + tail,
        'seeded_collector': 'def f(*args): return args\nz=[]\n' + tail,
        'seeded_nested': 'def g(): pass\ndef f(a): return g()\nz=[2]\n' + tail,
        'seeded_body_protected': 'def g(): pass\ndef f(a):\n try:\n  g()\n except TypeError:\n  pass\nz=[2]\n' + tail,
        'seeded_noniterable': 'def f(a): pass\nz=5\n' + tail,
        'body_error': body + 'def f(a,b):\n global marker\n marker = b\n return missing\nz=[8,3]\n' + tail,
        'body_assertion': body + 'def f(a,b):\n global marker\n marker = b\n assert a == 0 and missing == 3\n'
                             'z=[8,3]\n' + tail,
        'fault_after_write': body + 'def f(a,b):\n global marker\n marker = b\n return x + 1\n'
                                'def relay(v): return v\nx = relay(3 / 2)\nz=[8,3]\n' + tail,
        'missing_callee_first': 'assert missing_callee(*missing_spread) is None\n',
        'missing_spread_before_dispatch': 'f = 8\n' + tail.replace('*z', '*missing_spread'),
        'not_callable': 'f = 8\nz=[]\n' + tail,
        'too_many': body + 'z = [2,7,9]\n' + tail,
        'too_few': body + 'z = [2]\n' + tail,
        'outside_tuple': body + 'z = (2,7)\n' + tail,
        'outside_bound': body + 'z = [1,2,3,4,5,6,7,8,9]\n' + tail,
        'outside_noniterable': 'f = 8\nz=5\n' + tail,
        'refuse_non_name': body + tail.replace('*z', '*[2,7]'),
        'refuse_double_spread': body + 'z=[1]\n' + tail.replace('*z', '*z,*z'),
        'refuse_mixed_spread': body + 'z=[1]\n' + tail.replace('*z', '2,*z'),
        'refuse_message': body + 'z=[2,7]\n' + tail.replace('None\n', 'None, "message"\n'),
        'refuse_identity_negation': body + 'z=[2,7]\n' + tail.replace('is None', 'is not None'),
    })
    repo = Path(__file__).resolve().parents[1]
    def script(name):
        return runpy.run_path(str(repo / 'scripts' / name))

    replay = script('replay-python-legacy.py')
    emit = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))['emit']
    diagnostics = script('check-python-module-class.py')['LEAN']
    common = script('check-python-call-comparison.py')['LEAN'].split('private def observe')[0]
    common = common.replace('"after", "seen"].map', '"after", "seen", "f", "old"].map')
    summarize = script('check-python-lazy-chain-message.py')['LEAN'].replace(
        '      let conditions := Json.mkObj', '''      if name == "reached_order" then
        let reachedWrite := (List.range 32).any fun fuel =>
          let partialRun := Seeded.run .empty compiled .empty fuel
          match partialRun.completion, partialRun.residual.lookupGlobal "marker" with
          | .error .directCallFuelExhausted, some (.int 27) => partialRun.calls.isEmpty && partialRun.heap.next == 1
          | _, _ => false
        unless reachedWrite do throw (IO.userError "fuel cutoff lost reached write or issued a receipt")
      let conditions := Json.mkObj''')
    snippets = []
    for i, (name, source) in enumerate(cases.items()):
        _, marker, code = emit(ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{i}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarize "{name}" src{i}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + diagnostics + common + summarize, snippets)
    stock_run = script('check-python-saved-positional-defaults.py')['stock']
    stock = {label: stock_run(source) for label, source in cases.items()}
    # The later protected prefix is compiled, but the default Ordinary
    # namespace has no TypeError filter, unlike stock CPython.
    for label in ('pin_11', 'pin_19'):
        row = rows[label]
        assert stock[label]['error'] is None and row['error'] == ['NameError', "name 'TypeError' is not defined"], (label, row)
        assert row['entries'] == [0] and row['heap'] == row['seeded_heap'] == ['outside observations'], (label, row)
        assert row['seeded_error'] == row['error'] and row['seeded_calls'] == [['a', True]], (label, row)
        assert row['seeded_bindings'] == row['bindings'], (label, row)
    assert stock['pin_5']['entries'] == [['a', {'x': 1, 'y': 2}]]
    for label, row in rows.items():
        expected = stock[label]
        if label in ('pin_11', 'pin_19'):
            continue
        if label.startswith('refuse_'):
            reason = 'assertionMessage' if label == 'refuse_message' else 'expressionProfile'
            assert row['rejected'].endswith(f'.{reason}))'), (label, row)
            continue
        assert 'entries' in row, (label, row)
        if label.startswith('outside_') or label == 'seeded_noniterable':
            assert row['error'].endswith('.Completion.scalarProfile') and row['entries'] == [], (label, row)
            assert expected['error'] is None if label == 'outside_tuple' else expected['error'][0] == 'TypeError'
        else:
            assert len(row['entries']) == len(expected['entries']), (label, row, expected)
            arity = {'too_many': 'positionalArity 2 3', 'too_few': 'positionalArity 2 1', 'not_callable': 'notCallable'}
            if label in arity:
                assert expected['error'][0] == 'TypeError' and row['error'].endswith('.RuntimeError.' + arity[label])
            elif label == 'fault_after_write':
                assert row['error'].endswith('.Fault.unsupportedFloatOperand)'), (label, row)
            elif expected['error'] == ['AssertionError', ''] and label != 'body_assertion':
                assert row['error'] == {'kind': 'AssertionError', 'text': '', 'args': []}, (label, row)
            else:
                assert row['error'] == expected['error'], (label, row, expected)
            bindings = expected['bindings'].copy()
            if label == 'fault_after_write':
                bindings['x'], bindings['after'] = 'outside observations', None
            assert row['bindings'] == bindings, (label, row, bindings)
        assert row['seeded_heap'] == row['heap'], (label, row)
        paired = {'pin_4', 'pin_5', 'pin_6', 'reached_order', 'mutated_alias', 'rebound_spread',
                  'live_callee_alias', 'live_callee_replacement', 'empty', 'false_not_none', 'three_actuals',
                  'body_error', 'body_assertion', 'missing_callee_first', 'missing_spread_before_dispatch'}
        if label in paired:
            error = {'kind': 'AssertionError', 'text': '', 'args': []} if label == 'body_assertion' else row['error']
            assert row['seeded_error'] == error and row['seeded_bindings'] == row['bindings'], (label, row)
            callee = 'a' if label.startswith('pin_') else 'old' if label == 'live_callee_alias' else 'f'
            calls = [[callee, label not in ('body_error', 'body_assertion')]] if row['entries'] else []
            assert row['seeded_calls'] == calls, (label, row)
        elif label == 'fault_after_write':
            assert row['seeded_error'].endswith('.Fault.unsupportedFloatOperand)'), (label, row)
            assert row['seeded_calls'] == [['relay', True]] and row['seeded_bindings'] == row['bindings'], (label, row)
        else:
            assert row['seeded_error'].endswith('.ModuleFailure.unsupported') and row['seeded_calls'] == [], (label, row)
            assert row['seeded_bindings']['after'] is None, (label, row)
    assert rows['pin_5']['heap'] == ['outside observations']  # Only the source list, not a new tuple.
    for label, marker in {'reached_order': 27, 'mutated_alias': 19, 'rebound_spread': 83,
                          'live_callee_alias': 27, 'live_callee_replacement': 0,
                          'body_error': 3, 'body_assertion': 3, 'fault_after_write': 3}.items():
        assert rows[label]['bindings']['marker'] == marker, (label, rows[label])
        assert rows[label]['seeded_bindings']['marker'] == marker, (label, rows[label])
    assert rows['pin_5']['seeded_returns'] == ['Except.ok (Silmaril.Languages.Python.Core.Module.SeededCall.Value.none)']
    assert rows['three_actuals']['seeded_bindings']['marker'] == 273
    args.output.write_text(json.dumps(dict(pin=PIN, prefixes=HASHES, lean=rows, stock=stock), indent=2) + '\n')
    print(f'checked: {len(cases)} starred-list assertion source, refusal, priority and exact-prefix controls')


if __name__ == '__main__':
    main()
