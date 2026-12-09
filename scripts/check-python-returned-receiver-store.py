#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check RHS-first attribute stores to a real returned receiver."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-proxy-membership.py')))
CAPTURED = BASE['CAPTURED']
PIN = 'tests/python/programs/original/lambda-py/python-reference/scope/test-assign-field.py'
SHA = '5e494ca17058aa752c77d99fc6a16165180a8ba8a3eacaf9960e34d8afbb6c7a'
LEAN = BASE['LEAN'].replace('"C", "A", "T", "Meta"', '"A", "rhs", "replacement"').replace(
    '      ("proxyKeys", toJson Core.Closure.Class.ProxyNamespace.ViewType.mappingProxy.ownKeys), ("ordinary",',
    '      ("ordinary",').replace(
    '| .resume (.ok (.int n)) => some (toJson n)', '''| .resume (.ok (.int n)) => some (toJson n)
        | .resume (.ok (.linkedInstance obj)) => some (Json.mkObj
            [("instance", toJson obj.identity.address), ("class", toJson obj.classId.address)])''').replace(
    '| .linkedInstance obj => Json.mkObj [("instance", toJson obj.identity.address), ("class", toJson obj.classId.address),\n'
    '      ("live", toJson (Core.Closure.Class.instanceParts heap obj).isOk)]', '''| .linkedInstance obj =>
    let fields : List (String × String) := match Core.Closure.Class.instanceParts heap obj with
      | .ok (_, _, fields) => fields.map fun entry => (reprStr entry.1, reprStr entry.2)
      | .error _ => []
    Json.mkObj [("instance", toJson obj.identity.address), ("class", toJson obj.classId.address),
      ("live", toJson (Core.Closure.Class.instanceParts heap obj).isOk), ("fields", toJson fields)]''')


def run_model(jobs):
    CAPTURED['model'].__globals__['LEAN'] = LEAN
    return CAPTURED['model'](jobs)


def cpython(source, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, PIN, 'exec', dont_inherit=True)
    entries, resumes, pending = [], [], set()

    def trace(frame, event, arg):
        if frame.f_code.co_filename == PIN and frame.f_code is not code:
            if event == 'call':
                entries.append((frame.f_code.co_name, dict(frame.f_locals)))
            elif event == 'exception':
                pending.add(id(frame))
            elif event == 'return':
                resumes.append((frame.f_code.co_name, arg, id(frame) in pending))
                pending.discard(id(frame))
        return trace

    fault = None
    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as error:
        fault = error
    finally:
        sys.settrace(None)
    return env, fault, entries, resumes


def common(row):
    assert 'compiler' not in row, row
    CAPTURED['agree'](row)


def completion(row):
    return BASE['BASE']['completions'](row)


def normal(row):
    return BASE['BASE']['normal'](row)


def check_fields(row, name, value):
    fields = row['globals'][name]['fields']
    if value is None:
        assert fields == [], row
    else:
        assert len(fields) == 1 and 'points := [120]' in fields[0][0] and fields[0][1].endswith(f'.int {value})'), row


def receipt_names(row):
    return [name for name, _ in row['receipts']]


def physical(raw, spaces):
    lines = raw.splitlines(keepends=True)
    hashes = {n: hashlib.sha256(b''.join(lines[:n])).hexdigest() for n in range(1, len(lines) + 1)}
    jobs = [(f'pin:{n}:{mask}', mask, b''.join(lines[:n]).decode('ascii')) for n in hashes for mask in spaces]
    rows = run_model(jobs)
    for tag, mask, source in jobs:
        n = int(tag.split(':')[1])
        row = rows[tag]
        common(row)
        env, fault, entries, resumes = cpython(source, spaces[mask])
        if not mask.startswith('stock'):
            assert type(fault) is NameError and str(fault) == '__build_class__ not found'
            assert all('missingBuildClass' in value for value in completion(row)), row
            assert not row['heap'] and not row['receipts'] and not entries and not resumes, row
            assert row['globals']['a'] is None and not row['ordinary']['entries'] and not row['ordinary']['resumes'], row
            continue
        if n >= 2:
            assert type(env['a']) is env['A'], row
            assert row['globals']['a']['instance'] == 2 and row['globals']['a']['class'] == 1, row
            check_fields(row, 'a', 1 if n >= 4 else None)
        else:
            assert row['globals']['a'] is None, row
        if n >= 4:
            assert [name for name, _ in entries] == ['A', '<lambda>'] and entries[1][1]['x'] is env['a']
            assert resumes[1][1] is env['a'] and not resumes[1][2] and env['a'].x == 1
            assert row['ordinary']['entries'] == [0] and row['ordinary']['resumes'] == [{'instance': 2, 'class': 1}], row
            assert receipt_names(row).count('f') == 1 and '.linkedInstance' in dict(row['receipts'])['f'], row
            assert len(row['heap']) == len(rows[f'pin:3:{mask}']['heap']), row
        else:
            assert [name for name, _ in entries] == ['A'], (tag, entries)
            assert not row['ordinary']['entries'] and not row['ordinary']['resumes'] and 'f' not in receipt_names(row), row
        if n == 5 and not mask.endswith('preamble'):
            assert type(fault) is NameError and fault.name == '___assertEqual'
            assert all('nameError "___assertEqual"' in value for value in completion(row)), row
        else:
            assert fault is None and normal(row), row
    print('Five physical prefixes × seven actual recipes: 18 normals and 17 delivered faults')
    print('Lines 4–5 add 14 admissions, six normals including two actual whole-file normals')
    return {'hashes': hashes, 'rows': rows}


PRE = 'class A: pass\na = A()\nmarker = 1\n'
CONTROLS = {
    'rebind': PRE + '''b = A()
def f(obj): return obj
def replacement(obj):
 global marker
 marker = 6
 return b
def rhs():
 global f
 f = replacement
 return 7
f(a).x = rhs()
''',
    'callee_missing': PRE + '''def rhs():
 global marker
 marker = 3
 return 7
missing(a).x = rhs()
marker = 99
''',
    'argument_missing': PRE + '''def f(obj): return obj
def rhs():
 global marker
 marker = 3
 return 7
f(missing).x = rhs()
marker = 99
''',
    'binder': PRE + 'def f(obj, extra): return obj\nf(a).x = 7\nmarker = 99\n',
    'rhs_missing': PRE + 'missing_target(a).x = missing\nmarker = 99\n',
    'rhs_fault': PRE + '''def f(obj): return obj
def rhs():
 global marker
 marker = 4
 return missing
f(a).x = rhs()
marker = 99
''',
    'receiver_fault': PRE + '''def f(obj):
 global marker
 marker = 5
 return missing
f(a).x = 7
marker = 99
''',
    'bad_receiver': PRE + '''def f(obj):
 global marker
 marker = 6
 return 7
f(a).x = 7
marker = 99
''',
}


def controls(spaces):
    jobs = [(f'control:{kind}:{mask}', mask, text) for kind, text in CONTROLS.items() for mask in spaces]
    rows = run_model(jobs)
    for tag, mask, text in jobs:
        kind = tag.split(':')[1]
        row = rows[tag]
        common(row)
        env, fault, entries, resumes = cpython(text, spaces[mask])
        if not mask.startswith('stock'):
            assert type(fault) is NameError and str(fault) == '__build_class__ not found'
            assert all('missingBuildClass' in value for value in completion(row)), row
            assert not row['heap'] and not row['receipts'] and not entries and not resumes, row
            continue
        assert row['globals']['marker'] == env['marker'], row
        assert 'x' not in vars(env['a']), row
        check_fields(row, 'a', None)
        returned = [observation for name, observation in row['receipts'] if name in ('rhs', 'f')]
        calls = [name for name, _ in entries if name != 'A']
        assert len(row['ordinary']['entries']) == len(row['ordinary']['resumes']) == len(calls) == len(returned), row
        if kind == 'rebind':
            assert fault is None and env['b'].x == 7 and env['marker'] == 6 and calls == ['rhs', 'replacement']
            assert resumes[-1][1] is env['b'] and entries[-1][1]['obj'] is env['a']
            assert env['f'] is env['replacement'] and row['globals']['f'] == row['globals']['replacement'], row
            check_fields(row, 'b', 7)
            assert normal(row) and receipt_names(row)[-2:] == ['rhs', 'f'], row
            assert row['ordinary']['resumes'] == [7, {'instance': 4, 'class': 1}], row
        elif kind == 'rhs_missing':
            assert type(fault) is NameError and fault.name == 'missing' and not calls
            assert all('nameError "missing"' in value for value in completion(row)), row
        elif kind in ('callee_missing', 'argument_missing', 'receiver_fault', 'rhs_fault'):
            assert type(fault) is NameError and fault.name == 'missing'
            assert all('nameError "missing"' in value for value in completion(row)), row
            assert calls == (['f'] if kind == 'receiver_fault' else ['rhs']), row
            assert returned[0].startswith('Except.error' if kind.endswith('_fault') else 'Except.ok'), row
        elif kind == 'binder':
            assert type(fault) is TypeError and 'extra' in str(fault) and not calls
            assert all('positionalArity' in value for value in completion(row)), row
        else:
            assert type(fault) is AttributeError and fault.name == 'x' and calls == ['f'], row
            assert row['ordinary']['resumes'] == [7] and returned[0].startswith('Except.ok'), row
            assert row['seeded'].endswith('.unsupported)') and 'unsupportedClass' in row['ordinary']['completion'], row
    print('Unsupplied controls: four normals, 48 delivered faults, four reached store refusals')
    return rows


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    spaces, _ = CAPTURED['FIXED']['namespaces'](args.corpus)
    raw = (args.corpus / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA and len(raw.splitlines()) == 5
    result = {'physical': physical(raw, spaces), 'controls': controls(spaces)}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
