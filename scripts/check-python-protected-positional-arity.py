#!/usr/bin/env python3
"""Check the failure-only Seeded protected positional bridge against CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]

    def script(name):
        return runpy.run_path(str(repo / 'scripts' / name))

    peer = script('check-python-starred-list-assertion.py')
    hashes = {**peer['HASHES'],
              12: '00390282c2ac025716d7521c7facd66d68515c653785b1038266bc97f589d11b',
              18: '9c6d45db71557e06d48f202c4337553361789da1be7c91e52d90b785c9492678'}
    raw = (args.corpus / peer['PIN']).read_bytes()
    fragments = {n: b''.join(raw.splitlines(keepends=True)[:n]) for n in hashes}
    assert raw == fragments[19]
    assert {n: hashlib.sha256(fragment).hexdigest() for n, fragment in fragments.items()} == hashes
    call = ast.parse(raw).body[-2].body[0].value
    assert ast.dump(call) == ('Call(func=Name(id=\'a\', ctx=Load()), '
                             'args=[Constant(value=1), Constant(value=2), Constant(value=3)])')
    cases = {f'pin_{n}_{mode}': (fragment.decode(), mode)
             for n, fragment in fragments.items() for mode in ('stock', 'empty')}
    nullary_hashes = {
        1: '30c90e46c158e0ca631f77dd3eb5d1b57531f2124074138e7627409d1128f7ce',
        7: '60fef5004501dbf2a280f98cd0d72c0b45c7de4582ca12acdf316ade60ceecf2',
        8: 'c0a8dab90cf4c75c8db247bc845581855d4dac53dddc063b2caef909935b1630',
        9: 'e6ae30a6cdada3a089b2437a0e4536af42f9aa1a71f58bfa1a10bb4166e0d9f4',
        14: '97e8d1df9041f6cb71e5f4fd67d34db4dd3033ce0d6e6998d01b3ddf4a400dd7',
        15: 'a53c01fc46b25be67ea36a6192600ea738b9414cc11bedb9b7c866f42a95712e',
    }
    nullary_pin = (args.corpus / 'original/k-python/programs/testfunctions3.py').read_bytes()
    nullary_fragments = {n: b''.join(nullary_pin.splitlines(keepends=True)[:n]) for n in nullary_hashes}
    assert nullary_pin == nullary_fragments[15]
    assert {n: hashlib.sha256(fragment).hexdigest() for n, fragment in nullary_fragments.items()} == nullary_hashes
    cases.update({f'pin_nullary_{n}_{mode}': (fragment.decode(), mode)
                  for n, fragment in nullary_fragments.items() for mode in ('stock', 'empty')})
    base = 'marker=0\ndef f(a,b):\n global marker\n marker=99\n'
    suite = 'try:\n marker=7\n f(1,2,3)\n after=9\nexcept TypeError:\n x=marker\n'
    cases.update({name: (source, 'stock') for name, source in {
        'excess': base + suite,
        'missing_formal': base + suite.replace('1,2,3', '1'),
        'empty_actuals': base + suite.replace('1,2,3', ''),
        'live_operands': base + 'actual=50\n' + suite.replace(' marker=7', ' actual=3\n marker=7').replace('1,2,3', '1,2,actual'),
        'alias_reraise': (base + 'old=f\ndef f(a): pass\n' + suite.replace(' f(', ' old(').replace(' x=marker', ' raise')),
        'live_replacement': base + 'def f(a): pass\n' + suite.replace(' x=marker', ' raise'),
        'missing_filter': base + suite.replace('except TypeError:', 'except Absent:'),
        'invalid_filter': base + suite.replace(' marker=7', ' TypeError=8\n marker=7'),
        'nonmatching_filter': base + suite.replace(' marker=7', ' TypeError=ValueError\n marker=7'),
        'first_matching': base + suite.replace('except TypeError:', 'except NameError:\n x=10\nexcept Exception:'),
        'missing_callee_first': base + suite.replace('f(1,2,3)', 'absent(first_missing, second_missing, 3)'),
        'missing_operand_first': base + suite.replace('1,2,3', 'first_missing,second_missing,3'),
        'missing_operand_before_noncallability': base + 'f=8\n' + suite.replace('1,2,3', 'first_missing,2,3'),
        'refuse_bound_payload': base + suite.replace('except TypeError:', 'except TypeError as err:'),
        'refuse_collectors': 'marker=0\ndef f(*args): return args\n' + suite,
        'refuse_defaults': 'marker=0\ndef f(a,b=2): pass\n' + suite,
        'refuse_matching_arity': base + suite.replace('1,2,3', '1,2'),
        'refuse_large_actuals': base + suite.replace('1,2,3', '1,2,3,4'),
        'refuse_large_signature': 'marker=0\ndef f(a,b,c,d): pass\n' + suite,
        'refuse_nullary_signature': 'marker=0\ndef f(): pass\n' + suite,
        'refuse_noninteger_actual': base + 'last=False\n' + suite.replace('1,2,3', '1,2,last'),
        'refuse_outside_try': base + 'f(1,2,3)\n',
        'refuse_handler_body': base + 'try:\n raise TypeError\nexcept TypeError:\n f(1,2,3)\n',
        'refuse_destination_binding': base + suite.replace(' f(1,2,3)', ' seen=f(1,2,3)'),
        'refuse_nested_arguments': base + 'def g():\n global marker\n marker=8\n return 1\n' + suite.replace('1,2,3', 'g(),2,3'),
    }.items()})
    zero = base.replace('f(a,b)', 'f()')
    one = suite.replace('1,2,3', '1')
    cases.update({name: (source, 'stock') for name, source in {
        'nullary_one_int': zero + one,
        'nullary_matching': 'def f(): pass\n' + one.replace('f(1)', 'f()'),
        'nullary_live': zero + 'arg=6\n' + one.replace(' marker=7', ' arg=2\n marker=7').replace('f(1)', 'f(arg)'),
        'nullary_alias_reraise': zero + 'old=f\ndef f(a): pass\n' + one.replace(' f(', ' old(').replace(' x=marker', ' raise'),
        'nullary_missing_filter': zero + one.replace('except TypeError:', 'except Absent:'),
        'nullary_invalid_filter': zero + one.replace(' marker=7', ' TypeError=8\n marker=7'),
        'nullary_nonmatching_filter': zero + one.replace(' marker=7', ' TypeError=ValueError\n marker=7'),
        'nullary_first_matching': zero + one.replace('except TypeError:', 'except NameError:\n x=10\nexcept Exception:'),
        'nullary_missing_callee': zero + one.replace('f(1)', 'absent(missing)'),
        'nullary_missing_operand': zero + one.replace('f(1)', 'f(missing)'),
        'refuse_nullary_two_ints': zero + one.replace('f(1)', 'f(1,2)'),
        'refuse_nullary_nonint': zero + 'arg=False\n' + one.replace('f(1)', 'f(arg)'),
        'refuse_nullary_destination': zero + one.replace(' f(1)', ' seen=f(1)'),
        'refuse_nullary_nested': zero + 'def g():\n global marker\n marker=8\n return 1\n' + one.replace('f(1)', 'f(g())'),
        'refuse_nullary_bound_payload': zero + one.replace('except TypeError:', 'except TypeError as err:'),
    }.items()})
    replay = script('replay-python-legacy.py')
    emit = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))['emit']
    common = script('check-python-call-comparison.py')['LEAN'].split('private def observe')[0]
    diagnostics = script('check-python-module-class.py')['LEAN']
    summary = script('check-python-lazy-chain-message.py')['LEAN']
    summary = summary.replace('(source : Source.Module) : IO Unit', '(mode : String) (source : Source.Module) : IO Unit')
    summary = summary.replace('      let (events, state)', '''      let filters := if name.startsWith "pin_" then [("TypeError", Core.Closure.ExceptionClass.typeError)] else
        [("TypeError", .typeError), ("NameError", .nameError), ("ValueError", .valueError), ("Exception", .exception)]
      let space : Core.Module.SeededCall.Namespace := if mode == "stock" then
        ⟨[], filters.map fun (name, kind) => (name, .exceptionClass kind)⟩ else .empty
      let (events, state)''').replace('Seeded.callbackSession .empty .empty', 'Seeded.callbackSession space .empty')
    summary = summary.replace('let seeded := Seeded.run .empty', 'let seeded := Seeded.run space')
    snippets = []
    for i, (label, (source, mode)) in enumerate(cases.items()):
        _, marker, code = emit(ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{i}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarize "{label}" "{mode}" src{i}\nend\n')
    model = replay['run_batch'](repo, replay['PREAMBLE'] + diagnostics + common + summary, snippets)
    peers = {}
    for label, (source, mode) in cases.items():
        filters = (TypeError,) if label.startswith('pin_') else (TypeError, NameError, ValueError, Exception)
        env = {'__builtins__': ({kind.__name__: kind for kind in filters} if mode == 'stock' else {})}
        code = compile(source, label, 'exec', optimize=0)
        events = []

        def trace(frame, event, detail):
            if frame.f_code.co_filename == label:
                if event == 'call' and frame.f_code is not code:
                    events.append(['entry', frame.f_code.co_name, dict(frame.f_locals)])
                if event == 'exception':
                    kind, exc, _ = detail
                    events.append(['exception', frame.f_lineno, kind.__name__, str(exc)])
            return trace

        sys.settrace(trace)
        try:
            exec(code, env)
        except Exception as exc:
            error = [type(exc).__name__, str(exc)]
        else:
            error = None
        finally:
            sys.settrace(None)
        seen = {k: env.get(k) for k in ('x', 'h', 'c', 'marker', 'after', 'seen')}
        if label.startswith('pin_nullary_'):
            seen['c'] = 'function' if callable(seen['c']) else seen['c']
        peers[label] = dict(error=error, events=events, bindings=seen)
        row = model[label]
        if label.startswith(('pin_nullary_14_', 'pin_nullary_15_')):
            assert row['bindings'] == seen and not row['entries'], (label, row)
            assert row['error'] == error and row['seeded_calls'] == [], (label, row)
            assert row['heap'] == row['seeded_heap'] == [], (label, row)
            if mode == 'stock':
                assert error is None and seen['x'] == 6
            assert row['seeded_error'] == error and row['seeded_bindings'] == seen, (label, row)
            assert not any(event[0] == 'entry' for event in events)
            continue
        assert 'entries' in row, (label, row)
        refusal = label.startswith('refuse_')
        target = label.endswith('bound_payload')
        if target:
            assert row['error'].endswith('.Completion.scalarProfile'), (label, row)
        else:
            assert row['bindings'] == seen and len(row['entries']) == sum(event[0] == 'entry' for event in events), (label, row)
            if label in ('alias_reraise', 'live_replacement', 'nonmatching_filter', 'refuse_outside_try', 'refuse_handler_body'):
                expected = 1 if label == 'live_replacement' else 2
                assert error[0] == 'TypeError' and row['error'].endswith(f'.RuntimeError.positionalArity {expected} 3'), (label, row)
            elif label in ('nullary_alias_reraise', 'nullary_nonmatching_filter'):
                assert error[0] == 'TypeError' and row['error'].endswith('.RuntimeError.positionalArity 0 1'), (label, row)
            elif label in ('invalid_filter', 'nullary_invalid_filter'):
                assert error[0] == 'TypeError' and row['error'].endswith('.RuntimeError.invalidHandlerClass'), (label, row)
            else:
                assert row['error'] == error, (label, row)
        if label == 'refuse_collectors':
            assert row['heap'] == ['outside observations'] and row['seeded_heap'] == [], (label, row)
        else:
            assert row['heap'] == row['seeded_heap'], (label, row)
        if refusal:
            assert row['seeded_error'].endswith('.ModuleFailure.unsupported'), (label, row)
            assert row['seeded_bindings']['x'] is None and row['seeded_bindings']['after'] is None, (label, row)
            expected_calls = ([] if target else [['g', True], ['f', False]]
                              if label in ('refuse_nested_arguments', 'refuse_nullary_nested') else [['f', False]])
            assert row['seeded_calls'] == expected_calls, (label, row)
        else:
            assert row['seeded_error'] == row['error'] and row['seeded_bindings'] == row['bindings'], (label, row)
            expected_calls = ([['a', True]] if label.startswith('pin_') and not label.startswith(('pin_4_', 'pin_nullary_')) else
                              [['f', True]] if label == 'nullary_matching' else
                              [['absent', False]] if label in ('missing_callee_first', 'nullary_missing_callee') else
                              [['f', False]] if label.startswith('missing_operand') or label == 'nullary_missing_operand' else [])
            assert row['seeded_calls'] == expected_calls, (label, row)
    whole = peers['pin_19_stock']
    assert whole['events'] == [['entry', 'a', {'x': 1, 'y': 2}],
                               ['exception', 8, 'TypeError', 'a() argument after * must be an iterable, not int'],
                               ['exception', 15, 'TypeError', 'a() takes 2 positional arguments but 3 were given']]
    assert model['pin_12_stock']['seeded_bindings']['x'] == 3 and model['pin_19_stock']['seeded_bindings']['x'] == 4
    assert model['refuse_nested_arguments']['seeded_bindings']['marker'] == 8
    assert model['refuse_nullary_nested']['seeded_bindings']['marker'] == 8
    for n in (7, 8, 9):
        label = f'pin_nullary_{n}_stock'
        assert peers[label]['events'] == [['exception', 4, 'TypeError', 'c() takes 0 positional arguments but 1 was given']]
        assert model[label]['seeded_bindings']['x'] == 5 and model[label]['seeded_heap'] == []
    args.output.write_text(json.dumps(dict(prefixes=hashes, nullary_prefixes=nullary_hashes, lean=model, stock=peers), indent=2) + '\n')
    print(f'checked: {len(cases)} protected positional arity differential, priority and refusal controls')


if __name__ == '__main__':
    main()
