#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential controls for ordered decorated definition and final-only publication."""

import argparse
import json
from pathlib import Path
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-captured-call-arithmetic.py')))
BASE['model'].__globals__['LEAN'] = BASE['LEAN'].replace('"saved", "marker"', '"saved", "marker", "seen"')

# The selected inner decorator rewrites `a`, but the saved outer value
# still runs and reads the old `c`. The final function keeps its own default.
SAVE = '''def a(fn):
 global marker, seen
 marker = marker*10+3
 seen = c
 return fn
def b(fn):
 global marker, a
 marker = marker*10+2
 a = 0
 return fn
def pick():
 global marker
 marker = 1
 return b
c = 7
marker = 0
@a
@pick()
def c(x=4):
 return x
assert c() == 4
'''
LIVE = '''def a(fn): return fn
def b(fn): return 8
def pick():
 global a
 a = b
 return b
@pick()
@a
def c(): return 5
assert c == 8
'''

# source, CPython entries, Lean code rows, Seeded receipts, module fault
CASES = {
    'save': (SAVE, ['pick', 'b', 'a', 'c'], [2, 1, 0, 3], ['pick', 'pick', 'a', 'c'], None),
    'live': (LIVE, ['pick', 'b', 'b'], [2, 1, 1], ['pick', 'a', 'pick'], None),
    'read_failure': ('a = 0\nc = 7\n@a\n@missing\ndef c(): return 5\n', [], [], [], 'nameError'),
    'selector_failure': ('def a(fn): return fn\ndef pick():\n global marker\n marker=9\n return missing\n'
                         'c=7\n@a\n@pick()\ndef c(): return 5\n', ['pick'], [1], ['pick'], 'nameError'),
    'inner_failure': ('def a(fn):\n global marker\n marker=8\n return fn\ndef b(fn):\n global marker\n'
                      ' marker=9\n return missing\nc=7\n@a\n@b\ndef c(): return 5\n', ['b'], [1], ['b'], 'nameError'),
    'outer_failure': ('def a(fn):\n global marker\n marker=9\n return missing\ndef b(fn):\n'
                      ' return lambda: fn()+fn()\nc=7\n@a\n@b\ndef c(): return 5\n',
                      ['b', 'a'], [1, 0], ['b', 'a'], 'nameError'),
    'explicit_write': ('def a(fn):\n global c\n c=9\n return missing\nc=7\n@a\ndef c(): return 5\n',
                       ['a'], [0], ['a'], 'nameError'),
    'non_callable': ('a=0\nc=7\n@a\ndef c(): return 5\n', [], [], [], 'notCallable'),
    'arity': ('def a(): return 8\nc=7\n@a\ndef c(): return 5\n', [], [], [], 'positionalArity'),
}

MODEL_REFUSAL = ('def a(fn):\n global marker\n marker=9\n return (lambda: fn()+fn())()\n'
                 'c=7\n@a\ndef c(): return a\n')

REFUSALS = {
    'decorator_arguments': 'def a(fn): return fn\n@a(1)\ndef c(): return 5\n',
    'runtime_default': 'def a(fn): return fn\nx=4\n@a\ndef c(y=x): return y\n',
    'too_many': 'def a(fn): return fn\n@a\n@a\n@a\ndef c(): return 5\n',
}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    spaces, _ = BASE['FIXED']['namespaces'](args.corpus)
    rows = BASE['model']((f'{tag}:{mask}', mask, text) for mask in spaces for tag, text in (
        [(key, case[0]) for key, case in CASES.items()] + list(REFUSALS.items()) + [('model', MODEL_REFUSAL)]))
    for mask, space in spaces.items():
        for tag, (text, entries, keys, receipts, kind) in CASES.items():
            row = rows[f'{tag}:{mask}']
            env, error, frames, returned = BASE['cpython'](text, space)
            BASE['agree'](row)
            assert frames == entries and row['ordinary']['entries'] == keys, (tag, mask, frames, row)
            assert [receipt[0] for receipt in row['receipts']] == receipts, row
            assert len(row['ordinary']['resumes']) == len(keys), row
            for name in ('marker', 'seen'):
                assert row['globals'][name] == env.get(name), row
            if kind is None:
                assert error is None and row['ordinary']['completion'].endswith('.normal'), row
                assert row['seeded'] == 'Except.ok ()' and returned[-1] == row['ordinary']['resumes'][-1], row
                if tag == 'save':
                    assert env['marker'] == 123 and env['seen'] == 7 and env['a'] == row['globals']['a'] == 0
                    assert returned[1] is returned[2] is env['c'] and env['c'].__defaults__ == (4,)
                    assert row['globals']['c']['code'] == 3 and row['receipts'][-1][1].endswith('.int 4)'), row
            else:
                assert type(error) is (NameError if kind == 'nameError' else TypeError), (tag, error)
                assert row['globals']['c'] == env['c'] == (9 if tag == 'explicit_write' else 7), row
                assert all(kind in view for view in (row['seeded'], row['ordinary']['completion'])), row
                if receipts:
                    assert 'Except.error' in row['receipts'][-1][1], row
                if tag == 'outer_failure':
                    offset = int(mask.startswith('stock'))
                    assert row['heap'][offset:] == [{'code': 3, 'cells': [], 'closure': None},
                                                   {'closureCells': [offset]}], row
        model = rows[f'model:{mask}']
        BASE['agree'](model)
        env, error, entries, _ = BASE['cpython'](MODEL_REFUSAL, space)
        assert type(error) is TypeError and entries == ['a', '<lambda>', 'c', 'c'], (error, entries)
        assert model['ordinary']['entries'] == [0, 1, 2, 2] and len(model['ordinary']['resumes']) == 2, model
        assert all('unsupportedAugmentedAssignment' in view for view in (
            model['seeded'], model['ordinary']['completion'])), model
        assert not model['receipts'] and model['globals']['c'] == env['c'] == 7, model
        assert model['globals']['marker'] == env['marker'] == 9, model
        for tag in REFUSALS:
            assert 'compiler' in rows[f'{tag}:{mask}'], (tag, mask, rows[f'{tag}:{mask}'])
    if args.output:
        args.output.write_text(json.dumps(rows, indent=2) + '\n')
    print('Separate controls (seven masks): 14 normals, 49 delivered faults, 7 model refusals, 21 compiler refusals')


if __name__ == '__main__':
    main()
