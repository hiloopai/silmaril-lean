#!/usr/bin/env python3
"""Check saved positional literals, and localize the unchanged rank-5 cutoff."""

import argparse
import ast
import dis
import hashlib
import json
from pathlib import Path
import runpy
import sys
import types

PIN = 'original/k-python/programs/testfunctions11.py'
PREFIXES = {
    0: 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
    1: '31635ecd33da5e342a59eb0ba1926c2625f73f929790f5ab57da52a2a34e883b',
    2: '1949a1f31a59c3831dbd4763d78decb7d489491602b2e289c02c6ac5acaab25e',
    3: '90171ef93f0e747a65b7bf5a4b0ac170316098b3f8ab03d7a3b6f313874c8b86',
}


def stock(source):
    env, entries = {}, []
    code = compile(source, '<saved positional defaults>', 'exec', optimize=0)

    def trace(frame, event, _):
        if event == 'call' and frame.f_code.co_filename == code.co_filename and frame.f_code is not code:
            entries.append([frame.f_code.co_name, dict(frame.f_locals)])

    sys.setprofile(trace)
    try:
        exec(code, env)
    except (NameError, TypeError, AssertionError) as exc:
        error = [type(exc).__name__, str(exc)]
    else:
        error = None
    finally:
        sys.setprofile(None)
    f = env.get('f')
    return dict(error=error, entries=entries, defaults=f.__defaults__ if isinstance(f, types.FunctionType) else None,
                bindings={k: 'function' if isinstance(env.get(k), types.FunctionType) else env.get(k)
                          for k in ('x', 'h', 'c', 'marker', 'after', 'seen', 'f', 'old')})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    raw = (args.corpus / PIN).read_bytes()
    prefixes = {n: b''.join(raw.splitlines(keepends=True)[:n]) for n in PREFIXES}
    assert raw == prefixes[3]
    assert {n: hashlib.sha256(data).hexdigest() for n, data in prefixes.items()} == PREFIXES
    cases = {f'pin_{n}': data.decode() for n, data in prefixes.items()}
    definition, blank, call = raw.decode().splitlines(keepends=True)
    base = 'marker = 0\ndef f(a, b=4, c=5):\n global marker\n marker = marker + 1\n return a + b * 10 + c * 100\n'
    assigned_call = 'x = f(%s)\nafter = 9\n'
    cases.update({
        'no_defaults_conjunction': definition.replace('h=4, i=5', 'h, i'),
        'rank_arity_control': definition.partition(': assert')[0] + ':\n global marker\n marker = g + h + i\n' + blank + call,
        'omit_two': base + assigned_call % '1',
        'omit_one': base + assigned_call % '1, 0',
        'omit_none': base + assigned_call % '1, 0, 8',
        'alias': base + 'old = f\ndef f(a, b=8, c=9): return a + b * 10 + c * 100\n'
                        'x = old(1)\nh = f(1)\nafter = 9\n',
        'all_optional': 'def f(a=4, b=5, /): return a * 10 + b\n' + assigned_call % '',
        'captured_default': 'def f(a=7):\n def inner(): return a\n return inner\nc = f()\nx = c()\nafter = 9\n',
        'too_few': base + 'x = 17\n' + assigned_call % '',
        'too_many': base + 'x = 17\n' + assigned_call % '1, 2, 3, 4',
        'operand_before_arity': base + 'x = 17\n' + assigned_call % '1, 2, 3, missing',
        'callee_before_operand': base + 'x = 17\n' + assigned_call.replace('f(', 'missing_callee(') % 'missing',
        'live_noncallable': base + 'f = 8\nx = 17\n' + assigned_call % '1',
        'entered_error': base.replace('return a + b * 10 + c * 100', 'return missing') + 'x = 17\n' + assigned_call % '1',
        'preserve_prior_binding': 'f = 90\nmarker = 8\ndef f(a=7): return a\nafter = 9\n',
        'live_noncallable_operand_error': base + 'f = 8\nx = 17\n' + assigned_call % 'missing',
        'callee_saved_before_operand': ('def substitute(): return 30\n'
            'def arg():\n global f, marker\n f = substitute\n marker = 3\n return 1\n') +
            base + assigned_call % 'arg()',
        'refuse_name_default': 'seen = 7\ndef f(x=seen): return x\n',
        'refuse_display_default': 'def f(x=[]): return x\n',
        'refuse_annotation': 'def f(x: int=7): return x\n',
        'refuse_mixed_rest': 'def f(x=7, *rest): return x\n',
        'refuse_nine_formals': 'def f(a,b,c,d,e,f,g=7,h=8,i=9): return i\n',
        'three_saved_suffix': 'def f(x=7, y=8, z=9):\n global marker\n marker=x*100+y*10+z\nf()\n',
    })
    repo = Path(__file__).resolve().parents[1]
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    peer = runpy.run_path(str(repo / 'scripts/check-python-call-comparison.py'))['LEAN']
    peer = peer.replace('"after", "seen"].map', '"after", "seen", "f", "old"].map')
    snippets = []
    for n, (label, source) in enumerate(cases.items()):
        _, marker, code = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{n}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{label}" src{n}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + peer, snippets)
    reference = {label: stock(source) for label, source in cases.items()}
    code = compile(raw, PIN, 'exec', optimize=0)
    assert reference['pin_3']['entries'] == [['f', dict(zip('abcdeghi', [1, 2, 3, 4, 5, 6, 4, 5]))]]
    assert reference['pin_3']['error'] is None and reference['pin_3']['defaults'] == (4, 5)
    assert reference['pin_1']['entries'] == reference['pin_2']['entries'] == []
    if args.baseline:
        assert rows['no_defaults_conjunction']['rejected'].endswith('.expressionShape))')
        for label in ('pin_1', 'pin_2', 'pin_3', 'rank_arity_control'):
            assert rows[label]['rejected'].endswith('.parameterProfile))'), (label, rows[label])
    else:
        faults = {
            'too_few': 'positionalArity 1 0',
            'too_many': 'positionalArity 3 4',
            'live_noncallable': 'notCallable',
        }
        for label, row in rows.items():
            if label.startswith('refuse_'):
                assert reference[label]['error'] is None and row['rejected'].endswith('.parameterProfile))'), (label, row)
                continue
            ordinary = row['ordinary']
            expected = reference[label]
            if label in faults:
                assert expected['error'][0] == 'TypeError' and expected['entries'] == [], (label, expected)
                assert ordinary['error'].endswith('.RuntimeError.' + faults[label]), (label, row)
            else:
                assert ordinary['error'] == expected['error'], (label, row, expected)
            assert ordinary['bindings'] == expected['bindings'], (label, row, expected)
            assert ordinary['heap'] == ([7, {'tuple': [0]}] if label == 'captured_default' else []), (label, row)
            assert row['seeded_heap'] == [], (label, row)
            if label in ('pin_0', 'pin_1', 'pin_2', 'pin_3', 'no_defaults_conjunction',
                         'preserve_prior_binding', 'rank_arity_control', 'three_saved_suffix'):
                assert row['seeded_error'] is None and row['seeded_bindings'] == ordinary['bindings'], (label, row)
                assert row['seeded_calls'] == ([['f', True]] if label in ('pin_3', 'rank_arity_control', 'three_saved_suffix') else []), (label, row)
                continue
            assert row['seeded_bindings']['after'] is None, (label, row)
            # The saved ledger does not enable result binding. Earlier lookup
            # or non-callable errors still win, and a nested operand can run.
            delimited = {'operand_before_arity': 'missing', 'callee_before_operand': 'missing_callee',
                         'live_noncallable_operand_error': 'missing'}
            if label in delimited:
                assert row['seeded_error'] == ['NameError', f"name '{delimited[label]}' is not defined"], (label, row)
            elif label == 'live_noncallable':
                assert row['seeded_error'].endswith('.RuntimeError.notCallable'), (label, row)
            else:
                assert row['seeded_error'].endswith('.ModuleFailure.unsupported'), (label, row)
        assert rows['three_saved_suffix']['ordinary']['bindings']['marker'] == 789
        assert reference['three_saved_suffix']['defaults'] == (7, 8, 9)
        assert rows['rank_arity_control']['ordinary']['bindings']['marker'] == 15
        assert reference['rank_arity_control']['entries'] == reference['pin_3']['entries']
        assert rows['alias']['ordinary']['bindings']['h'] == 981
        assert rows['captured_default']['ordinary']['functions']['c']['captures'] == [0]
        assert rows['callee_saved_before_operand']['ordinary']['bindings']['marker'] == 4
        assert rows['callee_saved_before_operand']['ordinary']['bindings']['x'] == 541
        for label in ('too_few', 'too_many', 'operand_before_arity', 'callee_before_operand',
                      'live_noncallable', 'live_noncallable_operand_error', 'entered_error'):
            assert rows[label]['ordinary']['bindings']['x'] == 17 and rows[label]['ordinary']['bindings']['after'] is None
            assert rows[label]['ordinary']['bindings']['marker'] == int(label == 'entered_error')
    args.output.write_text(json.dumps(dict(pin=PIN, prefixes=PREFIXES, lean=rows, stock=reference,
                                          disassembly=dis.Bytecode(code).dis(),
                                          body_disassembly=dis.Bytecode(next(c for c in code.co_consts
                                                                             if isinstance(c, types.CodeType))).dis()),
                                      indent=2) + '\n')
    print(f'checked: {len(cases)} sources and exact prefixes')


if __name__ == '__main__':
    main()
