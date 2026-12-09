#!/usr/bin/env python3
"""Compare checked function-body numeric conjunctions against CPython 3.13.5."""

import argparse
import ast
import dis
import hashlib
import json
from pathlib import Path
import runpy
import sys
import types


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]
    peer = runpy.run_path(str(repo / 'scripts/check-python-saved-positional-defaults.py'))
    pin, hashes = peer['PIN'], peer['PREFIXES']
    raw = (args.corpus / pin).read_bytes()
    prefixes = {n: b''.join(raw.splitlines(keepends=True)[:n]) for n in hashes}
    assert raw == prefixes[3]
    assert {n: hashlib.sha256(data).hexdigest() for n, data in prefixes.items()} == hashes
    cases = {f'pin_{n}': prefix.decode() for n, prefix in prefixes.items()}
    peers = {
        'testfunctions1.py': {
            2: 'cf85c15f409ff012bd6453abad325897a302cbb619647852b0dca1e867e3b17c',
            4: '2b9382393ed30294bc2202096ee28bab6ed90f9ebfab57543dfacf4734377265',
            5: 'ec047496825971103275d75aa44d6bfb445ba2f7a90f4b90364f15ada0535e60',
            19: 'a6e4325ac7dcb8d3b323149cef0a7a7b1a244d96c57f8a21a9dd9d69891dd8cc',
        },
        'testfunctions5.py': {
            1: 'b95682a64f2ff37c154e7efb49a7a23e6d843ef2cf24949213020f6235361347',
            10: '06b07d0f6a4f2ca6e41701c6baa1eff9aa88af99039f1d597aa37c2e5395b967',
        },
    }
    for name, anchors in peers.items():
        source = (args.corpus / Path(pin).with_name(name)).read_bytes()
        for n, digest in anchors.items():
            prefix = b''.join(source.splitlines(keepends=True)[:n])
            assert hashlib.sha256(prefix).hexdigest() == digest, (name, n)
            cases[f'{Path(name).stem}_{n}'] = prefix.decode()
        assert prefix == source
    saved = cases['pin_2']
    defs = ('marker = 0\n'
            'def first():\n global marker\n marker = marker * 10 + 1\n return 1\n'
            'def second():\n global marker\n marker = marker * 10 + 2\n return 2\n'
            'def third():\n global marker\n marker = marker * 10 + 3\n return 3\n')
    tail = '\nf()\nafter = 9\n'
    calls = 'def f(): assert first() == 1 and second() == 2 and third() == 3'
    tab = 'def f(a, b): assert a == 1 and b == 2\n'
    float_binding = 'def relay(v): return v\nx = relay(3 / 2)\n'
    cases.update({
        'supply_both': saved + 'f(1, 2, 3, 4, 5, 6, 4, 5)\nafter = 9\n',
        'supply_h': saved + 'f(1, 2, 3, 4, 5, 6, 4)\nafter = 9\n',
        'override_h_false': saved + 'f(1, 2, 3, 4, 5, 6, 0)\nafter = 9\n',
        'override_i_false': saved + 'f(1, 2, 3, 4, 5, 6, 4, 0)\nafter = 9\n',
        'both_overrides': 'def f(g, h=4, i=5): assert g == 6 and h == 7 and i == 8\n'
                          'f(6, 7, 8)\nafter = 9\n',
        'int_then_missing_skipped': 'def f(a): assert a == 1 and missing == 2\nf(0)\nafter = 9\n',
        'int_then_missing_reached': 'def f(a): assert a == 1 and missing == 2\nf(1)\nafter = 9\n',
        'missing_first': 'def f(a): assert missing == 2 and a == 1\nf(0)\nafter = 9\n',
        'ordered_all': defs + calls + tail,
        'false_first': defs + calls.replace('== 1', '== 0') + tail,
        'false_second': defs + calls.replace('== 2', '== 0') + tail,
        'false_third': defs + calls.replace('== 3', '== 0') + tail,
        'exception_second': defs.replace('return 2', 'return missing') + calls + tail,
        'exception_skipped': defs.replace('return 2', 'return missing') + calls.replace('== 1', '== 0') + tail,
        'fault_second': float_binding + defs.replace('return 2', 'return x + 1') + calls + tail,
        'fault_skipped': float_binding + defs.replace('return 2', 'return x + 1') + calls.replace('== 1', '== 0') + tail,
        'read_fault_reached': float_binding + 'def f(a): assert a == 1 and x == 2\nf(1)\nafter = 9\n',
        'read_fault_skipped': float_binding + 'def f(a): assert a == 1 and x == 2\nf(0)\nafter = 9\n',
        'live_second': (defs + 'def replacement():\n global marker\n marker = marker * 10 + 9\n return 2\n'
                        'def first():\n global second, marker\n marker = 1\n second = replacement\n return 1\n' + calls + tail),
        'after_in_body': defs + 'def f():\n global after\n assert first() == 1 and second() == 2\n after = 9\nf()\n',
        'bool_call_result': 'def first(): return 0\ndef f(v): assert v == 1 and first() == False\nf(1)\n',
        'refuse_or': tab.replace('and', 'or'),
        'refuse_message': tab.replace('== 2', '== 2, "message"'),
        'refuse_nested': tab.replace('b == 2', '(b == 2 and a == 1)'),
        'refuse_order_relation': tab.replace('b == 2', 'b < 2'),
        'refuse_reverse_eq': tab.replace('b == 2', '2 == b'),
        'refuse_chain': tab.replace('b == 2', 'b == 2 == 2'),
        'refuse_truth_operand': tab.replace('b == 2', 'b'),
        'refuse_four': tab.replace('b == 2', 'b == 2 and a == 1 and b == 2'),
        'refuse_call_argument': tab.replace('b == 2', 'other(b) == 2'),
        'refuse_formal_callee': tab.replace('b == 2', 'b() == 2'),
    })
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))['emit']
    diagnostics = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    common = runpy.run_path(str(repo / 'scripts/check-python-call-comparison.py'))['LEAN'].split('private def observe')[0]
    common = common.replace('"after", "seen"].map', '"after", "seen", "f", "old"].map')
    summarize = runpy.run_path(str(repo / 'scripts/check-python-lazy-chain-message.py'))['LEAN']
    snippets = []
    for index, (label, source) in enumerate(cases.items()):
        _, marker, code = emitter(ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{index}' + code.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval summarize "{label}" src{index}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + diagnostics + common + summarize, snippets)
    stock = {label: peer['stock'](source) for label, source in cases.items()}
    assert stock['pin_1']['defaults'] == stock['pin_2']['defaults'] == (4, 5)
    assert stock['pin_1']['entries'] == stock['pin_2']['entries'] == []
    assert stock['pin_3']['error'] is None
    assert stock['pin_3']['entries'] == [['f', dict(zip('abcdeghi', [1, 2, 3, 4, 5, 6, 4, 5]))]]
    compiled = compile(raw, pin, 'exec', optimize=0)
    body = next(c for c in compiled.co_consts if isinstance(c, types.CodeType))
    assert [i.argval for i in dis.get_instructions(body) if i.opname == 'LOAD_FAST'] == ['g', 'h', 'i']
    if args.baseline:
        for label in ('pin_1', 'pin_2', 'pin_3', 'ordered_all', 'exception_second', 'testfunctions1_2',
                      'testfunctions1_4', 'testfunctions1_5', 'testfunctions1_19'):
            assert rows[label]['rejected'].endswith('.expressionShape))'), (label, rows[label])
    else:
        def diagnostic(error):
            if isinstance(error, dict):
                assert error == {'kind': 'AssertionError', 'text': '', 'args': []}
                return ['AssertionError', '']
            return error

        def refused(label, reason):
            assert rows[label]['rejected'].endswith(f'.{reason}))'), (label, rows[label])

        saved_controls = ('pin_1', 'pin_2', 'pin_3', 'supply_both', 'supply_h', 'override_h_false',
                          'override_i_false', 'both_overrides')
        for label in saved_controls:
            row = rows[label]
            assert row['seeded_bindings'] == row['bindings'] and row['bindings']['f'] == 'function', (label, row)
            assert diagnostic(row['seeded_error']) == diagnostic(row['error']), (label, row)
            assert row['seeded_heap'] == row['heap'] == [], (label, row)
            assert row['entries'] == ([] if label in ('pin_1', 'pin_2') else [0])
            assert row['seeded_calls'] == ([['f', row['error'] is None]] if row['entries'] else []), (label, row)

        for label, row in rows.items():
            if label.startswith('refuse_'):
                refused(label, 'bodyShape' if label == 'refuse_message' else 'expressionShape')
                continue
            if label == 'testfunctions1_19':
                assert stock[label]['error'] is None
                assert row['error'] == ['NameError', "name 'TypeError' is not defined"], (label, row)
                assert row['entries'] == [0] and row['heap'] == ['outside observations'], (label, row)
                assert row['seeded_error'] == row['error'], (label, row)
                assert row['seeded_calls'] == [['a', True]] and row['seeded_heap'] == row['heap'], (label, row)
                continue
            if label == 'testfunctions1_5':
                assert row['seeded_error'] is None, (label, row)
                assert row['seeded_calls'] == [['a', True]] and row['seeded_heap'] == row['heap'], (label, row)
            if label in ('testfunctions5_1', 'testfunctions5_10'):
                refused(label, 'parameterProfile')
                assert stock[label]['error'] is None
                continue
            assert len(row['entries']) == len(stock[label]['entries']), (label, row, stock[label])
            expected = stock[label]['bindings'].copy()
            if expected['x'] == 1.5:
                expected['x'] = 'outside observations'  # finite float in the module binding
            assert row['bindings'] == expected, (label, row, expected)
            assert row['heap'] == (['outside observations'] if label in ('testfunctions1_4', 'testfunctions1_5') else []), (label, row)
            if label in ('fault_second', 'read_fault_reached'):
                assert stock[label]['error'] == ['AssertionError', '']
                assert row['error'].endswith('.Fault.unsupportedFloatOperand)'), (label, row)
            else:
                assert diagnostic(row['error']) == stock[label]['error'], (label, row, stock[label])

        reached = {'ordered_all': 123, 'false_first': 1, 'false_second': 12, 'false_third': 123,
                   'exception_second': 12, 'exception_skipped': 1, 'fault_second': 12, 'fault_skipped': 1,
                   'live_second': 193, 'after_in_body': 12}
        for label, marker in reached.items():
            row = rows[label]
            assert row['bindings']['marker'] == row['seeded_bindings']['marker'] == marker, (label, row)
            # These controls use the already-admitted plain nullary discard.
            if label == 'fault_second':
                assert row['seeded_calls'] == [['relay', True]] and '.directCallFault' in row['seeded_error'], row
            else:
                prefix = [['relay', True]] if label == 'fault_skipped' else []
                assert row['seeded_calls'] == prefix + [['f', row['error'] is None]], (label, row)
                assert diagnostic(row['seeded_error']) == diagnostic(row['error']), (label, row)
        assert stock['supply_h']['entries'][0][1]['i'] == 5
        assert stock['override_h_false']['entries'][0][1]['h'] == 0
        assert stock['override_i_false']['entries'][0][1]['i'] == 0
    args.output.write_text(json.dumps(dict(pin=pin, prefixes=hashes, peers=peers, lean=rows, stock=stock,
                                          body_disassembly=dis.Bytecode(body).dis()), indent=2) + '\n')
    print(f'checked: {len(cases)} function-body conjunction sources and exact prefixes')


if __name__ == '__main__':
    main()
