#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check live named truth tests with a lazy single raise arm."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-captured-call-arithmetic.py')))
PIN = 'tests/python/programs/original/lambda-py/python-reference/types/types_truthy2.py'
SHA = '25957acbcea0c5b9a43efb800384453f1958d671954d1a1ab2a8f000fab7fded'
LEAN = BASE['LEAN'].replace('"saved", "marker"', '"saved", "marker", "C", "flag", "message"').replace(
    '    let captured := mask.startsWith "stock"', '''    let space := if tag.startsWith "control:" then
      space.bindGlobal "Err" (.exceptionClass .exception)
      else space
    let captured := mask.startsWith "stock"''').replace(
    '  | .function fn => Json.mkObj', '''  | .linkedClass cls => Json.mkObj [("class", toJson cls.identity.address), ("name", toJson cls.name),
      ("live", toJson (heap.liveClassDefinition cls).isSome)]
  | .linkedInstance obj => Json.mkObj [("instance", toJson obj.identity.address), ("class", toJson obj.classId.address),
      ("live", toJson (Core.Closure.Class.instanceParts heap obj).isOk)]
  | .function fn => Json.mkObj''')


def run_model(jobs):
    BASE['model'].__globals__['LEAN'] = LEAN
    return BASE['model'](jobs)


def cpython(source, initial, *, supplied=None):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    if supplied:
        env.update(supplied)
    code = compile(source, PIN, 'exec', dont_inherit=True)
    events, lines = [], []

    def trace(frame, event, arg):
        if frame.f_code.co_filename == PIN:
            if event == 'call' and frame.f_code is not code:
                events.append(frame.f_code.co_name)
            if event == 'line' and frame.f_code is code:
                lines.append(frame.f_lineno)
        return trace

    fault = None
    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as err:
        fault = err
    finally:
        sys.settrace(None)
    return env, fault, events, lines


def completions(row):
    return (row['ordinary']['completion'], row['seeded'])


def normal(row):
    return row['ordinary']['completion'].endswith('.normal') and row['seeded'] == 'Except.ok ()'


def physical(raw, spaces):
    lines = raw.splitlines(keepends=True)
    hashes = {n: hashlib.sha256(b''.join(lines[:n])).hexdigest() for n in range(1, len(lines) + 1)}
    jobs = [(f'pin:{n}:{mask}', mask, b''.join(lines[:n]).decode('ascii'))
            for n in hashes for mask in spaces]
    rows = run_model(jobs)
    for tag, mask, source in jobs:
        n = int(tag.split(':')[1])
        env, fault, entries, reached = cpython(source, spaces[mask])
        row = rows[tag]
        BASE['agree'](row)
        assert row['globals']['f'] == {'cells': [], 'closure': None, 'code': 0} and callable(env['f']), row
        assert not row['ordinary']['entries'] and not row['ordinary']['resumes'], row
        stock = mask.startswith('stock')
        if not stock and n >= 2:
            assert type(fault) is NameError and str(fault) == '__build_class__ not found'
            assert reached == [1, 2] and entries == [] and 'C' not in env and 'x' not in env
            assert all('missingBuildClass' in value for value in completions(row)), row
            assert row['globals']['C'] is row['globals']['x'] is None and not row['heap'] and not row['receipts'], row
        else:
            assert fault is None and normal(row), row
            if n == 1:
                assert reached == [1] and entries == [] and row['globals']['C'] is row['globals']['x'] is None, row
                assert not row['receipts'] and len(row['heap']) == int(stock), row
            else:
                assert reached == list(range(1, min(n, 5) + 1)) and entries == ['C']
                assert type(env['C']) is type and row['globals']['C'] == {'class': 1, 'name': 'C', 'live': True}, row
                if n == 2:
                    assert 'x' not in env and row['globals']['x'] is None and not row['receipts'], row
                    assert len(row['heap']) == 2, row
                else:
                    assert type(env['x']) is env['C'] and row['globals']['x'] == {'instance': 2, 'class': 1, 'live': True}, row
                    assert len(row['heap']) == 4 and [name for name, _ in row['receipts']] == ['C'], row
                    assert row == rows[f'pin:3:{mask}'], row
    print('Six physical prefixes × seven actual recipes: 27 normals, 15 missing-builder faults; lines 4–6 add 12 normals and nine faults')
    print('Whole: four actual normals, three missing-builder faults; no guard-frame entry, resumption or receipt')
    return {'hashes': hashes, 'rows': rows}


CONTROLS = {
    'lazy_function': '''def flag():
 global marker
 marker = 99
marker = 1
if not flag: raise absent(unread)
marker = 2
''',
    'lazy_scalar': 'flag = 3\nmarker = 1\nif not flag: raise absent(unread)\nmarker = 2\n',
    'live_raise': '''flag = 9
marker = 1
message = "live"
def change():
 global flag
 global marker
 flag = 0
 marker = 4
 return 1
change()
if not flag: raise Err(message)
marker = 99
''',
    'guard_missing': 'marker = 1\nif not flag: raise absent(unread)\nmarker = 99\n',
    'callee_missing': 'flag = 0\nmarker = 1\nif not flag: raise absent(unread)\nmarker = 99\n',
    'argument_missing': 'flag = 0\nErr = 7\nmarker = 1\nif not flag: raise Err(unread)\nmarker = 99\n',
    'noncallable': 'flag = 0\nErr = 7\nmarker = 1\nif not flag: raise Err("bad")\nmarker = 99\n',
    'outside_callable': '''def err(message):
 global marker
 marker = 3
 return 1
flag = 0
marker = 1
if not flag: raise err("bad")
marker = 99
''',
    'outside_truth': 'flag = []\nmarker = 1\nif not flag: raise Err("empty")\nmarker = 99\n',
    'opaque_guard': 'marker = 1\nif not __build_class__: raise Err("wrong")\nmarker = 2\n',
    'opaque_callee_missing': 'flag = 0\nmarker = 1\nif not flag: raise __build_class__(unread)\nmarker = 99\n',
}


def controls(spaces):
    supp = {'Err': Exception}
    jobs = [(f'control:{kind}:{mask}', mask, text) for kind, text in CONTROLS.items() for mask in spaces]
    rows = run_model(jobs)
    for tag, mask, source in jobs:
        kind = tag.split(':')[1]
        row = rows[tag]
        assert 'compiler' not in row, (tag, row)
        BASE['agree'](row)
        env, fault, calls, _ = cpython(source, spaces[mask], supplied=supp)
        entered = kind == 'live_raise'
        assert row['ordinary']['entries'] == ([0] if entered else []), row
        assert row['ordinary']['resumes'] == ([1] if entered else []), row
        if entered:
            assert len(row['receipts']) == 1 and row['receipts'][0][0] == 'change', row
            assert row['receipts'][0][1].startswith('Except.ok ') and row['receipts'][0][1].endswith('.int 1)'), row
        else:
            assert not row['receipts'], row
        stock = mask.startswith('stock')
        marker = 1 if kind.startswith(('outside_', 'opaque_')) else env['marker']
        assert row['globals']['marker'] == marker, row
        expected_heap = int(stock) + int(kind == 'outside_truth')
        assert len(row['heap']) == expected_heap, row
        if kind.startswith('lazy_'):
            assert fault is None and calls == [] and marker == 2 and normal(row), row
        elif entered:
            assert type(fault) is Exception and str(fault) == 'live' and calls == ['change'] and marker == 4
            assert env['flag'] == row['globals']['flag'] == 0, row
            for view in completions(row):
                payload = re.search(r'points := (\[[\d,\s]+\])', view)
                assert 'ExceptionInstance.text' in view and payload, row
                assert ''.join(map(chr, json.loads(payload[1]))) == 'live', row
        elif kind == 'opaque_guard' and stock:
            assert fault is None and calls == [] and env['marker'] == 2
            assert row['seeded'].endswith('.unsupported)') and 'unsupportedPreparedCall' in row['ordinary']['completion'], row
        elif kind.endswith('_missing') or kind == 'opaque_guard':
            name = {'guard_missing': 'flag', 'callee_missing': 'absent', 'argument_missing': 'unread',
                    'opaque_guard': '__build_class__',
                    'opaque_callee_missing': 'unread' if stock else '__build_class__'}[kind]
            assert type(fault) is NameError and fault.name == name and calls == []
            assert all(f'nameError "{name}"' in view for view in completions(row)), row
        elif kind == 'noncallable':
            assert type(fault) is TypeError and calls == []
            assert all('notCallable' in view for view in completions(row)), row
        else:
            if kind == 'outside_truth':
                assert type(fault) is Exception and str(fault) == 'empty' and calls == [] and env['marker'] == 1
            else:
                assert type(fault) is TypeError and calls == ['err'] and env['marker'] == 3
            assert row['seeded'].endswith('.unsupported)') and 'unsupportedPreparedCall' in row['ordinary']['completion'], row
    print('Explicit control namespace: 14 normals, 45 Python faults, 18 reached profile refusals')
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
    result = {'physical': physical(raw, spaces), 'controls': controls(spaces)}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
