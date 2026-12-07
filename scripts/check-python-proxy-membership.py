#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential check for stock class dictionary view type membership."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-truth-raise.py')))
CAPTURED = BASE['BASE']
PIN = 'tests/python/programs/original/k-python/programs/testobject1.py'
SHA = '7514882c352e3a36e013f93893c9ed6d703242b9c0a2cf3fd94b395c99db1df7'
LEAN = BASE['LEAN'].replace('"C", "flag", "message"', '"C", "A", "T", "Meta"').replace(
    '''    let space := if tag.startsWith "control:" then
      space.bindGlobal "Err" (.exceptionClass .exception)
      else space''', '''    let space := if tag.startsWith "supplied:" then
      space.bindGlobal "type" .stockTypeClass else space''').replace(
    'return Json.mkObj [("ordinary",', '''return Json.mkObj [
      ("proxyKeys", toJson Core.Closure.Class.ProxyNamespace.ViewType.mappingProxy.ownKeys), ("ordinary",''')


def run_model(jobs):
    CAPTURED['model'].__globals__['LEAN'] = LEAN
    return CAPTURED['model'](jobs)


def cpython(source, initial, *, supplied=False):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    if supplied:
        env['type'] = type
    code = compile(source, PIN, 'exec', dont_inherit=True)
    calls, lines = [], []

    def trace(frame, event, _):
        if frame.f_code.co_filename == PIN:
            if event == 'call' and frame.f_code is not code:
                calls.append(frame.f_code.co_name)
            if event == 'line' and frame.f_code is code:
                lines.append(frame.f_lineno)
        return trace

    fault = None
    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as error:
        fault = error
    finally:
        sys.settrace(None)
    return env, fault, calls, lines


def common(row):
    assert 'compiler' not in row, row
    CAPTURED['agree'](row)
    assert not row['ordinary']['entries'] and not row['ordinary']['resumes'] and not row['receipts'], row
    assert row['proxyKeys'] == list(type(type.__dict__).__dict__), row


def builder_missing(row, fault):
    assert type(fault) is NameError and str(fault) == '__build_class__ not found'
    assert all('missingBuildClass' in value for value in BASE['completions'](row)), row
    assert not row['heap'], row


def physical(raw, spaces):
    lines = raw.splitlines(keepends=True)
    hashes = {n: hashlib.sha256(b''.join(lines[:n])).hexdigest() for n in range(1, len(lines) + 1)}
    jobs = [(f'pin:{n}:{mask}', mask, b''.join(lines[:n]).decode('ascii')) for n in hashes for mask in spaces]
    rows = run_model(jobs)
    for tag, mask, source in jobs:
        n = int(tag.split(':')[1])
        env, fault, calls, reached = cpython(source, spaces[mask])
        row = rows[tag]
        common(row)
        if mask.startswith('stock'):
            assert fault is None and calls == ['A'] and reached == ([1, 3] if n == 3 else [1])
            cls = env['A']
            first, second = cls.__dict__, cls.__dict__
            assert type(cls) is type and first is not second
            assert type(first) is type(second) and list(type(first).__dict__) == row['proxyKeys']
            assert '__iter__' not in first and '__iter__' in type(first).__dict__
            assert BASE['normal'](row) and row['globals']['A'] == {'class': 1, 'name': 'A', 'live': True}, row
            assert len(row['heap']) == 2, row
        else:
            builder_missing(row, fault)
            assert calls == [] and reached == [1] and 'A' not in env and row['globals']['A'] is None
        assert row == rows[f'pin:1:{mask}'], row
    print('Three physical prefixes × seven actual recipes: 12 normals, nine missing-builder faults')
    print('Line 3 adds 7 admissions: four actual whole-file normals, three delivered missing-builder faults')
    return {'hashes': hashes, 'rows': rows}


CHAIN = '.__dict__.__class__.__dict__'
OWN = 'class Renamed:\n value_in_class = 1\nalias = Renamed\nRenamed = 7\nmarker = 1\n'
CONTROLS = {
    'alias': OWN + f'assert "keys" in alias{CHAIN}\nassert "value_in_class" not in alias{CHAIN}\nmarker = 2\n',
    'absent': OWN + f'assert "value_in_class" in alias{CHAIN}\nmarker = 99\n',
    'present': OWN + f'assert "copy" not in alias{CHAIN}\nmarker = 99\n',
    'missing': f'marker = 1\nassert "keys" in Unbound{CHAIN}\nmarker = 99\n',
    'rebound': OWN + f'assert "keys" in Renamed{CHAIN}\nmarker = 99\n',
    'metaclass': f'class Meta(type): pass\nclass C(metaclass=Meta): pass\nmarker = 1\nassert "keys" in C{CHAIN}\nmarker = 2\n',
}


def controls(spaces):
    jobs = [(f'{"supplied" if kind == "metaclass" else "control"}:{kind}:{mask}', mask, source)
            for kind, source in CONTROLS.items() for mask in spaces]
    rows = run_model(jobs)
    for tag, mask, source in jobs:
        _, kind, _ = tag.split(':')
        row = rows[tag]
        common(row)
        stock = mask.startswith('stock')
        env, fault, calls, _ = cpython(source, spaces[mask], supplied=kind == 'metaclass')
        if kind != 'missing' and not stock:
            builder_missing(row, fault)
            assert not calls and 'marker' not in env and row['globals']['marker'] is None, row
            continue
        if kind == 'metaclass':
            assert fault is None and type(env['C']) is env['Meta'] and env['marker'] == 2 and calls == ['Meta', 'C']
            assert row['globals']['C'] == {'class': 2, 'name': 'C', 'live': True}, row
            assert row['globals']['marker'] == 1 and len(row['heap']) == 3, row
        elif kind == 'missing':
            assert type(fault) is NameError and fault.name == 'Unbound' and calls == []
            assert all('nameError "Unbound"' in value for value in BASE['completions'](row)), row
            assert row['globals']['marker'] == env['marker'] == 1 and len(row['heap']) == int(stock), row
            continue
        else:
            assert calls == ['Renamed'] and env['Renamed'] == 7
            assert env['alias'].__name__ == 'Renamed' and 'value_in_class' in env['alias'].__dict__
            assert 'value_in_class' not in type(env['alias'].__dict__).__dict__
            assert row['globals']['alias'] == {'class': 1, 'name': 'Renamed', 'live': True}, row
            assert row['globals']['marker'] == env['marker'] and len(row['heap']) == 2, row
        if kind == 'alias':
            assert fault is None and env['marker'] == 2 and BASE['normal'](row), row
        elif kind in ('absent', 'present'):
            assert type(fault) is AssertionError and not fault.args and env['marker'] == 1, row
            assert all('assertionError' in value for value in BASE['completions'](row)), row
        else:
            if kind == 'rebound':
                assert type(fault) is AttributeError and fault.name == '__dict__' and env['marker'] == 1
            assert row['seeded'].endswith('.unsupported)') and 'unsupportedPreparedCall' in row['ordinary']['completion'], row
    print('Unsupplied controls: four normals, 27 delivered faults, four reached refusals')
    print('Explicit type supply: three missing-builder faults, four reached metaclass refusals')
    return rows


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    spaces, _ = CAPTURED['FIXED']['namespaces'](args.corpus)
    raw = (args.corpus / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA and len(raw.splitlines()) == 3
    result = {'physical': physical(raw, spaces), 'controls': controls(spaces)}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
