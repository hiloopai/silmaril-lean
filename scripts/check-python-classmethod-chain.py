#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the unchanged classmethod chain and independent reached phase controls."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

GET = runpy.run_path(str(Path(__file__).with_name('check-python-classmethod-get.py')))
WRAP, BASE, PIN, SHA = (GET[key] for key in ('WRAP', 'BASE', 'PIN', 'SHA'))
ORACLE = WRAP['IDENTITY']['observe']
LEAN = GET['LEAN'].replace('    let captured := mask.startsWith "stock"', '''    let space := if tag.startsWith "wrapper:pin:owner:" then
      space.bindGlobal "int" (.builtin .int)
      else space
    let captured := mask.startsWith "stock"''')


def model(jobs):
    BASE['model'].__globals__['LEAN'] = LEAN
    return BASE['model'](jobs)


def physical(raw, spaces):
    lines = raw.splitlines(keepends=True)
    jobs = [(f'wrapper:pin:owner:{n}:{mask}', mask, b''.join(lines[:n]).decode('ascii'))
            for n in range(4, 7) for mask in spaces]
    rows = model(jobs)
    for tag, mask, text in jobs:
        n = int(tag.split(':')[3])
        env, fault, traced = ORACLE(text, spaces[mask], supplied={'classmethod': classmethod, 'int': int})
        assert fault is None and len(traced) == n - 3
        assert all(code is env['a'].__func__.__code__ and loc['x'] is int for code, loc in traced)
        row = rows[tag]
        BASE['agree'](row)
        cap = int(mask.startswith('stock'))
        WRAP['wrapper'](row, 'a', cap, 0)
        assert row['seeded'] == 'Except.ok ()' and row['ordinary']['completion'].endswith('.normal'), row
        assert row['ordinary']['entries'] == [0] * (n - 3), row
        assert len(row['ordinary']['resumes']) == n - 3 and all(
            value.endswith('.none') for value in row['ordinary']['resumes']), row
        assert len(row['heap']) == cap + 1 + n - 3, row
        assert len(row['receipts']) == n - 3 and all(
            label == 'a.__get__()' and result.endswith('.none)') for label, result in row['receipts']), row
        for address in range(cap + 1, cap + 1 + n - 3):
            assert_method(row, address, 'int', [0, [], None])
    print('Constructor + int: 21 unchanged normal prefixes, including seven whole normals; 42 linked entries/resumptions/receipts per trace/runner')
    return rows


def assert_method(row, address, owner, function):
    assert row['heap'][address] == {'method': address, 'live': True, 'function': function,
                                   'owner': f'Silmaril.Languages.Python.Core.Closure.ClassMethodOwner.{owner}'}, row


TARGET = '''@wrap
def a(x):
 global got, marker
 got = x
 marker = 4
 return 19
'''
CAPTURE = '''def capture(fn):
 def body(x):
  global got, marker, saved
  got = x
  saved = fn
  marker = 4
  return 19
 return body
@wrap
@capture
def a(x): return x
def choose():
 global a, owner, marker
 a = 7
 owner = float
 marker = 2
 return 5
owner = int
'''
EFFECTS = '''def f():
 global marker
 marker = 2
 return 5
def g():
 global marker
 marker = 3
 return 7
'''
CASES = {
    'explicit': TARGET + 'a.__get__(None, float)()\nresult = marker\n',
    'fallback': TARGET + 'int = float\na.__get__(5, None)()\nresult = marker\n',
    'retained': CAPTURE + 'a.__get__(choose(), owner)()\nresult = marker\n',
    'missing_receiver': EFFECTS + 'absent.__get__(f(), int)()\nresult = 7\n',
    'missing_attr': EFFECTS + 'a = 7\na.__get__(f(), int)()\nresult = 7\n',
    'missing_actual': EFFECTS + TARGET + 'a.__get__(f(), absent)()\nresult = 7\n',
    'invalid_pair': TARGET + 'a.__get__(None, None)()\nresult = 7\n',
    'zero_arity': TARGET + 'a.__get__()()\nresult = 7\n',
    'three_arity': EFFECTS + TARGET + 'a.__get__(f(), g(), 0)()\nresult = 7\n',
    'outside_owner': EFFECTS + TARGET + 'a.__get__(f(), g())()\nresult = 7\n',
    'binder_fault': '@wrap\ndef a(): return 19\n' + EFFECTS + 'a.__get__(f(), int)()\nresult = 7\n',
    'body_fault': '@wrap\ndef a(x):\n global got, marker\n got = x\n marker = 4\n return absent\n'
                  'a.__get__(5, int)()\nresult = 7\n',
}


def controls(spaces):
    jobs = [(f'wrapper:control:get:{kind}:{mask}', mask, source)
            for kind, source in CASES.items() for mask in spaces]
    rows = model(jobs)
    for tag, mask, text in jobs:
        kind = tag.split(':')[3]
        env, fault, traced = ORACLE(text, spaces[mask], supplied={'wrap': classmethod, 'int': int, 'float': float})
        row = rows[tag]
        BASE['agree'](row)
        completion, entry, resumes = (row['ordinary'][field] for field in ('completion', 'entries', 'resumes'))
        receipts = [pair[0] for pair in row['receipts']]
        cap = int(mask.startswith('stock'))
        names = [code.co_name for code, _ in traced]
        assert row['globals']['marker'] == (3 if kind == 'outside_owner' else env.get('marker')), row
        assert row['globals']['result'] == (None if kind == 'outside_owner' else env.get('result')), row
        if kind in ('explicit', 'fallback', 'retained'):
            owner = int if kind == 'fallback' else float
            assert fault is None and row['seeded'] == 'Except.ok ()' and completion.endswith('.normal'), row
            assert env['got'] is traced[-1][1]['x'] is owner and row['globals']['got'] == owner.__name__ + ' type', row
            assert row['globals']['marker'] == row['globals']['result'] == 4 and resumes[-1] == 19, row
            if kind == 'retained':
                assert names == ['capture', 'choose', 'body'] and entry == [0, 3, 1], row
                assert receipts == ['capture', 'choose', 'a.__get__()'] and len(resumes) == 3, row
                assert env['a'] == row['globals']['a'] == 7 and env['owner'] is float, row
                assert env['saved'] is traced[0][1]['fn']
                assert row['heap'][cap] == row['globals']['saved'] == {'code': 2, 'cells': [], 'closure': None}, row
                assert row['heap'][cap + 1] == {'closureCells': [cap]}, row
                assert len(row['heap']) == cap + 4, row
                assert_method(row, cap + 3, 'float', [1, [cap], cap + 1])
            else:
                assert names == ['a'] and entry == [0] and resumes == [19] and receipts == ['a.__get__()'], row
                assert traced[0][0] is env['a'].__func__.__code__ and len(row['heap']) == cap + 2, row
                assert_method(row, cap + 1, owner.__name__, [0, [], None])
        elif kind == 'body_fault':
            assert type(fault) is NameError and fault.name == 'absent' and names == ['a']
            assert env['got'] is int and row['globals']['got'] == 'int type' and row['globals']['marker'] == 4, row
            assert entry == [0] and len(resumes) == 1 and receipts == ['a.__get__()'], row
            assert all('nameError "absent"' in s for s in (row['seeded'], completion, row['receipts'][0][1])), row
            assert len(row['heap']) == cap + 2
            assert_method(row, cap + 1, 'int', [0, [], None])
        else:
            reached = {'binder_fault': ['f'], 'missing_actual': ['f'], 'three_arity': ['f', 'g'],
                       'outside_owner': ['f', 'g']}.get(kind, [])
            assert len(entry) == len(resumes) == len(reached) and receipts == reached, row
            # Only binder failure has already allocated a method; it never enters a.
            assert len(row['heap']) == cap + int(kind not in ('missing_receiver', 'missing_attr')) + int(kind == 'binder_fault'), row
            if kind == 'outside_owner':
                assert fault is None and names == ['f', 'g', 'a'] and traced[-1][1]['x'] == 7
                assert 'unsupportedPreparedCall' in completion and row['seeded'].endswith('.unsupported)'), row
            else:
                assert names == reached and 'result' not in env
                if kind == 'binder_fault':
                    assert type(fault) is TypeError and all('positionalArity 0 1' in s for s in (completion, row['seeded'])), row
                    assert_method(row, cap + 1, 'int', [0, [], None])
                elif kind in ('missing_receiver', 'missing_actual'):
                    assert type(fault) is NameError and fault.name == 'absent'
                    assert all('nameError "absent"' in s for s in (completion, row['seeded'])), row
                elif kind == 'missing_attr':
                    assert type(fault) is AttributeError and fault.name == '__get__'
                    GET['assert_exception'](row, 'attributeError', str(fault))
                else:
                    assert type(fault) is TypeError
                    GET['assert_exception'](row, 'typeError', str(fault))
    print('Independent chain controls: 21 normals, 56 delivered faults, seven reached unsupported-owner refusals')
    return rows


def shape_refusals():
    sources = ('a.__get__(5, int)(0)\n', 'result = a.__get__(5, int)()\n', 'a.other(5, int)()\n',
               'a.__get__(5, int)(x=0)\n')
    jobs = [(f'shape:{n}', 'true_empty', TARGET + text) for n, text in enumerate(sources)]
    rows = model(jobs)
    assert all('compiler' in row for row in rows.values()), rows
    return rows


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    spaces, _ = BASE['FIXED']['namespaces'](args.corpus)
    raw = (args.corpus / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA and len(raw.splitlines()) == 6
    result = {'physical': physical(raw, spaces), 'controls': controls(spaces), 'shapes': shape_refusals()}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
