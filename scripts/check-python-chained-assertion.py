#!/usr/bin/env python3
"""Check the Ordinary nullary returned-callee assertion prerequisite on CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

PIN = 'original/k-python/programs/testscope1.py'
PREFIXES = {
    1: '5a361ff4a8804de1551efd8d6e56a444d97ffe19a9e29e7ed5a524b0da464014',
    5: '094bb72f339303cc317ae58e4773e89302aac9b3f061968e9ef6bc31dee907b2',
    6: '6b959b0f124e3280962037221f867463140fa5677aa86d8037e67fa2cc6855d1',
    7: 'cebc69367229c1fe86bfaedaabddbdaac5e450cc75132a88d43bec94646d724a',
    8: '7614b6cc34474e0ac6f66a70d4d6d30547f56712f4479d9982095f139ab80e0b',
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    assert sys.version_info[:3] == (3, 13, 5), sys.version
    pin = (args.corpus / PIN).read_bytes()
    assert hashlib.sha256(pin).hexdigest() == PREFIXES[8]
    cases = {}
    for line, digest in PREFIXES.items():
        prefix = b''.join(pin.splitlines(keepends=True)[:line])
        assert hashlib.sha256(prefix).hexdigest() == digest, line
        cases[f'pin_{line}'] = prefix.decode()
    prefix = cases['pin_7']
    suffix = 'after = 9\n'
    factory = (
        'marker = 0\n'
        'def bad(): return 25\n'
        'def a():\n global a, marker, seen\n marker = marker + 10\n y = 6\n'
        ' def b():\n  global marker\n  marker = marker + 1\n  return %s\n'
        ' seen = b\n a = bad\n return b\n'
    )
    cases.update({
        'condition': prefix + 'assert a()() == 6\n' + suffix,
        'condition_once': (factory % 'y') + 'assert a()() == 6\n' + suffix,
        'condition_alias_live': (factory % 'y') + 'saved = a\na = bad\nassert saved()() == 6\n' + suffix,
        'condition_mismatch': (factory % 'y') + 'assert a()() == 5\n' + suffix,
        'condition_inner_error': (factory % 'y + missing') + 'assert a()() == 6\n' + suffix,
        'condition_factory_error': ('marker = 0\ndef factory():\n global marker\n marker = 3\n'
                                    ' return missing\nassert factory()() == 0\n') + suffix,
        'condition_missing_factory': 'assert missing()() == 0\n' + suffix,
        'condition_noncallable_result': (factory % 'y').replace(' return b\n', ' return y\n') +
                                        'assert a()() == 6\n' + suffix,
        'condition_bool': 'def b(): return 0\ndef a(): return b\nassert a()() == False\n' + suffix,
        'condition_negative': 'x = -1\ndef b(): return x\ndef a(): return b\nassert a()() == -1\n' + suffix,
        'condition_fault': ('def relay(value): return value\nf = relay(3 / 2)\n' + (factory % 'y + f') +
                            'assert a()() == 6\n' + suffix),
        'refuse_message': prefix + 'assert a()() == 6, "unused"\n',
        'refuse_inner_args': prefix + 'assert a(0)() == 6\n',
        'refuse_outer_args': prefix + 'assert a()(0) == 6\n',
        'refuse_keyword': prefix + 'assert a()(arg=0) == 6\n',
        'refuse_reverse': prefix + 'assert 6 == a()()\n',
        'refuse_chain': prefix + 'assert a()() == 6 == 6\n',
        'refuse_deeper': prefix + 'assert a()()() == 6\n',
        'refuse_not_equal': prefix + 'assert a()() != 10\n',
        'refuse_nonliteral': prefix + 'assert a()() == x\n',
        'refuse_text': prefix + 'assert a()() == "text"\n',
        'refuse_protected': prefix + 'try:\n assert a()() == 6\nexcept TypeError:\n pass\n',
    })
    repo = Path(__file__).resolve().parents[1]
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    peer = runpy.run_path(str(repo / 'scripts/check-python-call-comparison.py'))
    snippets = []
    for i, (label, source) in enumerate(cases.items()):
        _, marker, code = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{i}' + code.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval observe "{label}" src{i}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + peer['LEAN'], snippets)
    assert rows.keys() == cases.keys()
    stock = {label: peer['stock'](source) for label, source in cases.items()}
    for label, row in rows.items():
        expected = stock[label]
        if label == 'refuse_message':
            assert expected['error'] is None and row['rejected'].endswith('.assertionMessage))'), (label, row)
            continue
        if label.startswith('refuse_'):
            reason = 'statementProfile' if label == 'refuse_protected' else 'expressionProfile'
            assert row['rejected'].endswith(f'.{reason}))'), (label, row)
            continue
        assert 'ordinary' in row, (label, row)
        result = row['ordinary']
        error = expected['error']
        if label == 'condition_noncallable_result':
            assert error == ['TypeError', "'int' object is not callable"]
            error = 'Silmaril.Languages.Python.Core.Closure.RuntimeError.notCallable'
        if label == 'condition_fault':
            assert error == ['AssertionError', ''] and result['error'].endswith('.unsupportedFloatOperand)'), row
        else:
            assert result['error'] == error, (label, row, expected)
        assert result['bindings'] == expected['bindings'], (label, row, expected)
        captured = {'pin_8', 'condition', 'condition_once', 'condition_alias_live', 'condition_mismatch',
                    'condition_inner_error', 'condition_noncallable_result', 'condition_fault'}
        assert result['heap'] == ([6, {'tuple': [0]}] if label in captured else []), (label, row)
        if label in captured - {'condition', 'pin_8'}:
            assert expected['captures'] == [6] and result['functions']['seen']['captures'] == [0], (label, row)
            assert result['functions']['seen']['tuple'] == 1, row
        if label == 'pin_8':
            assert row['seeded_error'] is None and row['seeded_bindings'] == result['bindings'], (label, row)
            assert row['seeded_heap'] == result['heap'] and row['seeded_calls'] == [['a', True], ['a()', True]], row
        elif label.startswith('condition'):
            assert row['seeded_error'].endswith('.unsupported'), (label, row)
            calls = [['relay', True]] if label == 'condition_fault' else []
            assert row['seeded_heap'] == [] and row['seeded_calls'] == calls, (label, row)
            assert row['seeded_bindings']['marker'] == (0 if 'marker = 0' in cases[label] else None), (label, row)
            assert row['seeded_bindings']['seen'] is None and row['seeded_bindings']['after'] is None, (label, row)
        else:
            assert row['seeded_error'] is None and row['seeded_bindings'] == result['bindings'], (label, row)
    assert stock['condition_once']['bindings']['marker'] == 11
    assert stock['condition_fault']['bindings']['marker'] == 11
    assert stock['condition_inner_error']['bindings']['marker'] == 11
    assert stock['condition_noncallable_result']['bindings']['marker'] == 10
    args.output.write_text(json.dumps(dict(pin=PIN, prefixes=PREFIXES, lean=rows, stock=stock), indent=2) + '\n')
    print(f'passed: {len(cases)} chained assertion differentials, refusals and exact prefixes')


if __name__ == '__main__':
    main()
