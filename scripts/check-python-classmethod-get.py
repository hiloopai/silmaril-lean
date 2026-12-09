#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check explicit classmethod binding and named nullary bound invocation."""

import argparse
import dis
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

WRAP = runpy.run_path(str(Path(__file__).with_name('check-python-classmethod-wrapper.py')))
BASE, PIN, SHA = (WRAP[key] for key in ('BASE', 'PIN', 'SHA'))
LEAN = WRAP['LEAN'].replace('"b", "wrap"', '"b", "wrap", "m", "n", "owner", "got"').replace(
    '    let captured := mask.startsWith "stock"', '''    let space := if tag.startsWith "wrapper:control:get:" then
      (space.bindGlobal "int" (.builtin .int)).bindGlobal "float" (.builtin .float)
      else space
    let captured := mask.startsWith "stock"''').replace(
    '  | .classMethod wrapper => Json.mkObj', '''  | .classMethodAccess (.bound method) => Json.mkObj [
      ("method", toJson method.identity.address), ("owner", toJson (reprStr method.owner)),
      ("live", toJson ((Core.Closure.ClassMethod.prepareBound heap method []).isOk)),
      ("function", toJson [toJson method.function.code.key,
        toJson (method.function.captures.toArray.toList.map (·.address)),
        toJson (method.function.closureTuple.map (·.address))])]
  | .stockBuiltin .int => toJson ("int type" : String)
  | .stockBuiltin .float => toJson ("float type" : String)
  | .classMethod wrapper => Json.mkObj''')

DIRECT = '''@wrap
def a(x):
 global got, marker
 got = x
 marker = 3
 return 11
'''
CAPTURED = '''def capture(fn):
 def body(x):
  global got, marker, saved
  got = x
  saved = fn
  marker = 3
  return 11
 return body
@wrap
@capture
def a(x): return x
'''
PICK = '''def pick():
 global a, marker
 a = 7
 marker = 2
 return 5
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
CONTROLS = {
    'fallback': DIRECT + 'm = a.__get__(5)\nresult = m()\n',
    'explicit': DIRECT + 'owner = float\nm = a.__get__(None, owner)\nowner = int\nresult = m()\n',
    'retained': CAPTURED + PICK + 'm = a.__get__(pick(), None)\nresult = m()\n',
    'fresh': DIRECT + 'm = a.__get__(5, int)\nn = a.__get__(5, int)\n',
    'lookup_missing': EFFECTS + 'm = 9\nm = absent.__get__(f(), int)\n',
    'lookup_scalar': EFFECTS + 'a = 7\nm = 9\nm = a.__get__(f(), int)\n',
    'actual_fault': EFFECTS + DIRECT + 'm = 9\nm = a.__get__(f(), absent)\n',
    'outside_owner': EFFECTS + DIRECT + 'm = 9\nm = a.__get__(f(), g())\n',
    'invalid_pair': DIRECT + 'm = 9\nm = a.__get__(None, None)\n',
    'zero_arity': DIRECT + 'm = 9\nm = a.__get__()\n',
    'three_arity': EFFECTS + DIRECT + 'm = 9\nm = a.__get__(f(), g(), 0)\n',
    'binder_fault': '@wrap\ndef a(): return 11\nm = a.__get__(5, int)\nresult = 9\nresult = m()\n',
    'body_fault': DIRECT.replace('return 11', 'return absent') +
    'm = a.__get__(5, int)\nresult = 9\nresult = m()\nmarker = 99\n',
}


def observe(text, initial):
    return WRAP['IDENTITY']['observe'](text, initial, supplied={'wrap': classmethod, 'int': int, 'float': float})


def method(row, name, address, owner, fn, cells=(), closure=None):
    value = row['globals'][name]
    assert value == {'method': address, 'owner': f'Silmaril.Languages.Python.Core.Closure.ClassMethodOwner.{owner}',
                     'live': True, 'function': [fn, list(cells), closure]}, row
    assert row['heap'][address] == value, row


def effects(spaces):
    BASE['model'].__globals__['LEAN'] = LEAN
    jobs = [(f'wrapper:control:get:{kind}:{mask}', mask, text) for kind, text in CONTROLS.items() for mask in spaces]
    rows = BASE['model'](jobs)
    for tag, mask, text in jobs:
        kind = tag.split(':')[3]
        row = rows[tag]
        BASE['agree'](row)
        env, fault, traced = observe(text, spaces[mask])
        traced_names = [code.co_name for code, _ in traced]
        ordinary = row['ordinary']
        receipts = [entry[0] for entry in row['receipts']]
        cap = int(mask.startswith('stock'))
        if kind in ('fallback', 'explicit', 'retained', 'fresh', 'binder_fault', 'body_fault'):
            owner = float if kind == 'explicit' else int
            assert env['m'].__self__ is owner
            if kind == 'retained':
                assert traced_names == ['capture', 'pick', 'body'] and receipts == ['capture', 'pick', 'm'], row
                assert env['saved'] is traced[0][1]['fn'] and env['a'] == row['globals']['a'] == 7, row
                assert env['m'].__func__.__closure__[0].cell_contents is env['saved']
                assert ordinary['entries'] == [0, 3, 1] and len(ordinary['resumes']) == 3, row
                assert row['heap'][cap] == row['globals']['saved'] == {'code': 2, 'cells': [], 'closure': None}, row
                assert row['heap'][cap + 1] == {'closureCells': [cap]}, row
                assert len(row['heap']) == cap + 4, row
                method(row, 'm', cap + 3, 'int', 1, (cap,), cap + 1)
            else:
                assert env['m'].__func__ is env['a'].__func__
                expected_calls = [] if kind in ('binder_fault', 'fresh') else ['m']
                assert receipts == expected_calls and ordinary['entries'] == ([] if not expected_calls else [0]), row
                assert len(row['heap']) == cap + (3 if kind == 'fresh' else 2), row
                method(row, 'm', cap + 1, owner.__name__, 0)
            if kind == 'fresh':
                assert fault is None and not traced and not ordinary['resumes']
                assert env['m'] is not env['n'] and env['m'].__self__ is env['n'].__self__
                assert env['m'].__func__ is env['n'].__func__
                method(row, 'n', cap + 2, 'int', 0)
            elif kind == 'binder_fault':
                assert type(fault) is TypeError and not traced
                assert env['result'] == row['globals']['result'] == 9 and not ordinary['resumes'], row
                assert all('positionalArity 0 1' in s for s in (row['seeded'], ordinary['completion'])), row
            elif kind == 'body_fault':
                assert type(fault) is NameError and fault.name == 'absent' and traced_names == ['a']
                assert env['got'] is traced[0][1]['x'] is owner and row['globals']['got'] == 'int type', row
                assert env['result'] == row['globals']['result'] == 9 and row['globals']['marker'] == env['marker'] == 3, row
                assert len(ordinary['resumes']) == 1 and receipts == ['m'], row
                assert all('nameError "absent"' in s for s in (row['seeded'], ordinary['completion'], row['receipts'][0][1])), row
            else:
                assert fault is None and env['result'] == row['globals']['result'] == 11, row
                assert env['got'] is traced[-1][1]['x'] is owner and row['globals']['got'] == owner.__name__ + ' type'
                assert env['marker'] == row['globals']['marker'] == 3 and ordinary['resumes'][-1] == 11, row
                assert row['seeded'] == 'Except.ok ()' and ordinary['completion'].endswith('.normal'), row
        else:
            reached = {'actual_fault': ['f'], 'outside_owner': ['f', 'g'], 'three_arity': ['f', 'g']}.get(kind, [])
            assert traced_names == receipts == reached and len(ordinary['entries']) == len(ordinary['resumes']) == len(reached), row
            assert row['globals']['marker'] == env.get('marker') and row['globals']['m'] == 9, row
            assert len(row['heap']) == cap + int(not kind.startswith('lookup_')), row
            if kind == 'outside_owner':
                assert fault is None and env['m'].__self__ == 7 and env['m'].__func__ is env['a'].__func__
                assert 'unsupportedPreparedCall' in ordinary['completion'] and row['seeded'].endswith('.unsupported)'), row
            else:
                assert env['m'] == 9
                if kind in ('lookup_missing', 'actual_fault'):
                    expected = 'absent'
                    assert type(fault) is NameError and fault.name == expected
                    assert all(f'nameError "{expected}"' in v for v in (ordinary['completion'], row['seeded'])), row
                elif kind == 'lookup_scalar':
                    assert type(fault) is AttributeError and fault.name == '__get__'
                    assert_exception(row, 'attributeError', str(fault))
                else:
                    text = {'invalid_pair': '__get__(None, None) is invalid',
                            'zero_arity': ' expected at least 1 argument, got 0',
                            'three_arity': ' expected at most 2 arguments, got 3'}[kind]
                    assert type(fault) is TypeError and str(fault) == text
                    assert_exception(row, 'typeError', text)
    print('Separate binding/invocation controls: 28 normals, 56 delivered faults, seven reached model refusals')
    return rows


def assert_exception(row, kind, message):
    for value in (row['seeded'], row['ordinary']['completion']):
        payload = re.search(r'points := (\[[\d,\s]+\])', value)
        assert kind in value and payload and ''.join(map(chr, json.loads(payload[1]))) == message, row


def physical_prefixes(raw, spaces):
    # Constructor-only model runs reach the first accessor, but cannot read int.
    # The CPython owner-supplied oracle checks the unchanged computed callee.
    lines = raw.splitlines(keepends=True)
    jobs = []
    for n in range(4, 7):
        prefix = b''.join(lines[:n])
        text = prefix.decode('ascii')
        code = compile(prefix, PIN, 'exec', dont_inherit=True)
        for line in range(4, n + 1):
            ops = [i for i in dis.get_instructions(code) if i.positions.lineno == line]
            assert [i.opname for i in ops][:8] == [
                'LOAD_NAME', 'LOAD_ATTR', 'LOAD_CONST', 'LOAD_CONST' if line == 5 else 'LOAD_NAME',
                'CALL', 'PUSH_NULL', 'CALL', 'POP_TOP'], ops
            assert ops[0].argval == 'a' and ops[1].argval == '__get__' and [ops[k].arg for k in (4, 6)] == [2, 0]
        for mask in spaces:
            jobs.append((f'wrapper:pin:{n}:{mask}', mask, text))
            oracle = WRAP['IDENTITY']['observe']
            _, fault, entries = oracle(text, spaces[mask], supplied={'classmethod': classmethod})
            assert type(fault) is NameError and fault.name == 'int' and not entries
            env, fault, entries = oracle(text, spaces[mask], supplied={'classmethod': classmethod, 'int': int})
            assert fault is None and len(entries) == n - 3
            assert all(code is env['a'].__func__.__code__ and frame['x'] is int for code, frame in entries)
    rows = WRAP['model'](jobs)
    for row in rows.values():
        BASE['agree'](row)
        assert all('nameError "int"' in view for view in (row['seeded'], row['ordinary']['completion'])), row
        assert not row['ordinary']['entries'] and not row['ordinary']['resumes'] and not row['receipts'], row
    print('Physical lines 4–6: CPython reaches 1/2/3 calls with constructor and int; constructor only stops at int')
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
    WRAP['owner_controls']()
    result = {'pin': physical_prefixes(raw, spaces), 'controls': effects(spaces)}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
