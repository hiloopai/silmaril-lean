#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay independent instance readback controls and isolated suffix statements."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

STOCK = runpy.run_path(str(Path(__file__).with_name('check-python-stock-class-field-store.py')))
DOC = STOCK['DOC']
NAMES = (*STOCK['NAMES'], 'D')
SETUP = 'class A: pass\nB = A\na = B()\nA.x = 17\n'
ALIASED = SETUP + 'b = a\n'
CONTROLS = {
    'class-and-instance-alias': SETUP + 'assert B.x == 17\nb = a\nassert b.x == 17\n',
    'own-shadow': SETUP + 'def c():\n a.x = 19\n return 5\nA.y = c()\n'
                          'B.x = 23\nassert B.x == 23\nb = a\nassert b.x == 19\n',
    'rebound-class-name': SETUP + 'A = 2\nassert B.x == 17\nb = a\nassert b.x == 17\n',
    'rebound-instance-name': SETUP + 'class D: x = 8\nb = D()\nassert b.x == 8\nassert a.x == 17\n',
    'nonmatching': ALIASED + 'assert b.x == 6\nmarker = 1\n',
    'left-fault-before-rhs': ALIASED + 'x = 0\ndef c():\n global x\n x += 1\n return 6\nassert b.z == c()\n',
    'saved-before-rhs': ALIASED + 'x = 0\ndef c():\n global x\n x += 1\n a.x = 23\n return 17\n'
                               'assert b.x == c()\nmarker = 1\n',
    'readback-rhs-fault': ALIASED + 'x = 0\ndef c():\n global x\n x += 1\n a.x = 23\n assert False\n'
                                'assert b.x == c()\nmarker = 1\n',
}
FAULTS = {'nonmatching': 'AssertionError', 'left-fault-before-rhs': 'AttributeError',
          'readback-rhs-fault': 'AssertionError', 'suffix-11': 'AssertionError',
          'suffix-13': 'NameError', 'suffix-14': 'AssertionError'}


def inspect(env):
    a, b = env.get('a'), env.get('b')
    return dict(aliases=None if a is None or b is None else a is b,
                owners={name: [cls for cls in ('A', 'B', 'D') if type(value) is env.get(cls)]
                        for name, value in [('a', a), ('b', b)] if value is not None},
                own={name: list(map(list, vars(value).items())) for name, value in [('a', a), ('b', b)]
                     if value is not None}, marker=env.get('marker'))


def check(key, row, actual):
    label, mask = key.rsplit('/', 1)
    stock = mask.startswith('stock')
    if label == 'suffix-10':
        assert 'statementProfile' in row['compiler'], (key, row)
        if stock:
            assert actual['fault'] is None and actual['own']['a'] == [['x', 7]], (key, actual)
        return
    STOCK['verify'](key, row, actual, label, NAMES)
    if not stock:
        assert actual['deliveries'] == [1] and actual['fault']['text'] == '__build_class__ not found', (key, actual)
        return
    fault = actual['fault']
    assert (fault and fault['type']) == FAULTS.get(label), (key, actual)
    if fault:
        assert len(actual['deliveries']) == 1, (key, actual)
    if label == 'suffix-13':
        assert fault['name'] == 'setattr' and not actual['callbacks'], (key, actual)
    expected_callbacks = label in ('own-shadow', 'saved-before-rhs', 'readback-rhs-fault')
    assert [kind for kind, _ in actual['callbacks']] == (['call', 'return'] if expected_callbacks else []), (key, actual)
    assert [name for name, _ in row['receipts']] == (
        ['B', 'D'] if label == 'rebound-instance-name' else
        (['A'] if label.startswith('suffix-') else ['B']) + (['c'] if expected_callbacks else [])), (key, row)
    values = row['globals']
    assert values['marker'] == actual['marker'], (key, row)
    if actual['aliases'] is not None and 'b' in actual['own']:
        assert (values['a']['instance'] == values['b']['instance']) == actual['aliases'], (key, row)
    for name, entries in actual['own'].items():
        obj = values[name]
        assert obj['live'] and row['heap'][obj['dict']] == entries, (key, row, actual)
        for cls in actual['owners'][name]:
            assert obj['class'] == values[cls]['class'], (key, row, actual)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--corpus', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    raw = (args.corpus / 'tests/python/programs' / STOCK['PIN']).read_bytes()
    assert sha256(raw).hexdigest() == STOCK['DIGEST']
    # One original statement per control, with independent setup and no
    # injected setattr. None of these executions is a prefix of the pin.
    suffix = {f'suffix-{i}': line.decode() for i, line in enumerate(raw.splitlines(keepends=True), 1) if i >= 9}
    sources = {**CONTROLS, **{tag: 'class A: pass\nA.x = 6\na = A()\n' + line for tag, line in suffix.items()}}
    recipes, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    actual = {f'{tag}/{mask}': STOCK['oracle'](text, f'{tag}/{mask}', recipe, inspect, NAMES)
              for tag, text in sources.items() for mask, recipe in recipes.items()}
    lean = STOCK['LEAN'].replace('"c", "saved", "prior"', '"c", "marker", "saved", "prior"')
    DOC['model'].__globals__['LEAN'] = lean
    rows = DOC['model'](sources)
    assert rows.keys() == actual.keys()
    args.output.write_text(json.dumps(dict(rows=rows, cpython=actual, suffix=suffix), indent=2) + '\n')
    for key, row in rows.items():
        check(key, row, actual[key])
    print(f'{len(rows)} independent readback and isolated-suffix controls; no augmented pin runs')


if __name__ == '__main__':
    main()
