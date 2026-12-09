#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Audit ordered keyword spread phases on unchanged kwarg.py and separate controls."""

import argparse
import hashlib
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
FIXED = runpy.run_path(str(ROOT / 'scripts/check-python-fixed-keyword-collector.py'))
DIRECT = FIXED['DIRECT']
ORACLE = DIRECT['oracle']
PARITY = DIRECT['COLLECTOR']['parity']


def controls():
    def helper(left, right):
        assert left == right

    supplied = {'__builtins__': {'___assertEqual': helper}}
    captured = {'__name__': '__main__', '__builtins__': {'__name__': 'builtins', '__build_class__': __build_class__}}
    definition = 'def f(a,b=2,**kw):\n    return (a,b,kw)\n'
    cases = [
        ('overwrite', 'supplied', supplied, definition + 'result = f(11,**{"z":3,"x":1,"z":7})\n',
         None, [['z',7],['x',1]]),
        ('live_alias', 'supplied', supplied, definition + 'd={"z":7,"q":1}\ne=d\nd["q"]=8\n'
         'result=f(11,**e,b=22,x=4,**{"y":9})\n', None, [['z',7],['q',8],['x',4],['y',9]]),
        ('empty_spread', 'supplied', supplied, definition + 'd={}\nresult=f(11,**d)\n', None, []),
        ('merge_duplicate', 'supplied', supplied, definition + 'result=f(11,x=1,**{"x":2},**missing)\n',
         "f() got multiple values for keyword argument 'x'", [[['x',2]]]),
        ('after_spread_group', 'supplied', supplied, definition + 'result=f(11,**{"x":2},x=3,z=missing)\n',
         'missing', [[['x',2]]]),
        ('after_spread_merge', 'supplied', supplied, definition + 'result=f(11,**{"x":2},x=3,**missing)\n',
         "f() got multiple values for keyword argument 'x'", [[['x',2]]]),
        ('binding_duplicate', 'supplied', supplied, definition + 'result=f(11,**{"a":2},**{})\n',
         "f() got multiple values for argument 'a'", [[['a',2]], []]),
        ('binding_later_fault', 'supplied', supplied, definition + 'result=f(11,**{"a":2},**missing)\n',
         'missing', [[['a',2]]]),
        ('nonmapping_masks_later', 'supplied', supplied, definition + 'result=f(11,**7,**missing)\n',
         'f() argument after ** must be a mapping, not int', []),
        ('nonstrings_after_merge', 'supplied', supplied, definition + 'result=f(11,**{1:2},**{"z":7})\n',
         'keywords must be strings', [[[1,2]], [['z',7]]]),
        ('nonstrings_later_fault', 'supplied', supplied, definition + 'result=f(11,**{1:2},**missing)\n',
         'missing', [[[1,2]]]),
        ('nonstrings_merge_overlap', 'supplied', supplied, definition + 'result=f(11,**{1:2},**{True:3},**missing)\n',
         "f() got multiple values for keyword argument 'True'", [[[1,2]], [[True,3]]]),
        ('display_value_fault', 'supplied', supplied, definition + 'result=f(11,x=1,**{"x":2,"z":value_missing})\n',
         'value_missing', []),
        ('display_key_first', 'supplied', supplied, definition + 'result=f(11,**{key_missing:value_missing})\n',
         'key_missing', []),
        ('positionals_first', 'supplied', supplied, definition + 'result=f(pos_missing,**{key_missing:1})\n',
         'pos_missing', []),
        ('captured_owner_retained', 'stock_builtin', captured, definition + 'alias=f\n__name__="after"\n'
         'result=alias(11,**{"x":2},**{"x":3})\n',
         "__main__.f() got multiple values for keyword argument 'x'", [None, [['x',2]], [['x',3]]]),
        ('live_owner_at_def', 'stock_builtin', captured, '__name__="earlier"\n' + definition + '__name__="after"\n'
         'result=f(11,**7)\n', 'earlier.f() argument after ** must be a mapping, not int', [None]),
    ]
    rows = FIXED['rows_for']((label, mask, source) for label, mask, _, source, _, _ in cases)
    for label, mask, space, source, fault, expected in cases:
        row = rows[label]
        env, error, _, entries, calls = ORACLE(source, space, helper)
        assert not calls
        if fault is None:
            assert error is None and len(entries) == 1 and env['result'][2] is entries[0]['kw'], (label, error)
            assert list(env['result'][2].items()) == [tuple(item) for item in expected], label
            PARITY(row, [0], ['f'])
            b = 22 if label == 'live_alias' else 2
            dictionary = FIXED['tuple_ref'](row, 'result', [11,b], expected)
            assert env['result'][:2] == (11,b)
            if 'd' in env:
                assert env['result'][2] is not env['d'] and dictionary != row['globals']['d'], label
            if label == 'live_alias':
                assert env['e'] is env['d'] and row['globals']['e'] == row['globals']['d']
                assert row['heap'][row['globals']['d']['dict']] == [['z',7],['q',8]]
        else:
            assert not entries and 'result' not in env, (label, entries)
            if fault.isidentifier():
                assert type(error) is NameError and error.name == fault, (label, error)
                PARITY(row, [], [], f'nameError "{fault}"')
            else:
                assert type(error) is TypeError and str(error) == fault, (label, error)
                PARITY(row, [], [], 'ExceptionClass.typeError')
                FIXED['match_type_error'](row, error)
            heap = row['heap']
            if mask.startswith('stock'):
                assert 'Value.namespaceDictionaryData' in heap[0]
                heap = [None, *heap[1:]]
            assert heap == expected and row['globals']['result'] is None, (label, row)
    print(f'{len(rows)} separate keyword spread controls passed')


def pinned(corpus):
    path, digest = FIXED['PIN']
    raw = (corpus / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest
    physical = raw.splitlines(keepends=True)
    spaces, helper = FIXED['namespaces'](corpus)
    cases = []
    # The dual-collector replay owns the later physical prefixes.
    for n in range(1, 19):
        text = b''.join(physical[:n]).decode()
        try:
            compile(text, path, 'exec', dont_inherit=True)
        except SyntaxError:
            continue
        cases.extend((f'{n}:{mask}', mask, text) for mask in spaces)
    rows = FIXED['rows_for'](cases)
    new_normal, new_faults = 0, 0
    for tag, mask, text in cases:
        n = int(tag.split(':')[0])
        row = rows[tag]
        env, fault, _, entries, helpers = ORACLE(text, spaces[mask], helper)
        missing = n >= 2 and mask in ('true_empty','stock_builtin','stock_helpers_builtin')
        assert (type(fault) is NameError and fault.name == '___assertEqual') if missing else fault is None
        assert 'compiler' not in row, row
        if n < 13:
            continue   # Retained and checked separately by the #8909 regression.
        if missing:
            assert not entries and not helpers
            PARITY(row, [], [], 'nameError "___assertEqual"')
            assert len(row['heap']) == int(mask.startswith('stock'))
            new_faults += 1
        else:
            assert env['t2'] == (11,2,{'c':33,'d':44}) and env['t2'][2] is entries[2]['kwargs']
            assert env['t1'][2] is not env['t2'][2] and len(entries) == 3
            assert list(env['t2'][2]) == ['c','d']
            receipts = ['<lambda>', '___assertEqual', 'f'] + ['___assertEqual'] * 3 + ['f']
            receipts += ['___assertEqual'] * min(3,n-13)
            PARITY(row, [0,1,1], receipts)
            first = FIXED['tuple_ref'](row, 't1', [11,22], [])
            second = FIXED['tuple_ref'](row, 't2', [11,2], [['c',33],['d',44]])
            assert first != second and row['heap'][second['dict']-1] == [['d',44]]
            if n >= 16:
                assert row['heap'][-1] == [['c',33],['d',44]]
                assert second['dict'] < len(row['heap'])-1
            assert len(helpers) == receipts.count('___assertEqual')
            new_normal += 1
    assert (new_normal, new_faults) == (24,18)
    print(f'{len(rows)} actual-mask observations through line 18; '
          f'6 spread-slice admissions: {new_normal} normals, {new_faults} delivered NameErrors per runner')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3,13,5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path)
    args = parser.parse_args()
    controls()
    if args.corpus:
        pinned(args.corpus)
