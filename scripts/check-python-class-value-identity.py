#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the class-object identity prerequisite, not stock descriptor dispatch."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-captured-call-arithmetic.py')))
PIN = 'tests/python/programs/original/k-python/programs/testclassmethod.py'
SHA = 'f4d4f746affa61292345ae825d226cec0813edae2dae2134fecbf8d37439eb22'
LEAN = BASE['LEAN'].replace('"saved", "marker"', '"saved", "marker", "seen", "int", "float"').replace(
    '    let captured := mask.startsWith "stock"', '''    let space := if tag.startsWith "supplied:" then
      { space with moduleGlobals := ("float", .builtin .float) ::
          (if tag.startsWith "supplied:missing_rhs:" then space.moduleGlobals else
            ("int", .builtin .int) :: space.moduleGlobals) }
      else space
    let captured := mask.startsWith "stock"''')
BASE['model'].__globals__['LEAN'] = LEAN


def observe(text, initial, *, supplied=None):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    if supplied:
        env.update(supplied)
    code = compile(text, PIN, 'exec', dont_inherit=True)
    traced, fault = [], None

    def trace(frame, event, arg):
        if frame.f_code.co_filename == PIN and event == 'call' and frame.f_code is not code:
            traced.append((frame.f_code, dict(frame.f_locals)))
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except (NameError, AssertionError, AttributeError, TypeError) as err:
        fault = err
    finally:
        sys.settrace(None)
    return env, fault, traced


def pinned(raw, spaces):
    lines = raw.splitlines(keepends=True)
    hashes, jobs = {}, []
    for n in range(1, 7):
        prefix = b''.join(lines[:n])
        hashes[n] = hashlib.sha256(prefix).hexdigest()
        try:
            compile(prefix, PIN, 'exec', dont_inherit=True)
        except SyntaxError:
            assert n == 1
        else:
            jobs.extend((f'{n}:{mask}', mask, prefix.decode('ascii')) for mask in spaces)
    rows = BASE['model'](jobs)
    for key, mask, text in jobs:
        row = rows[key]
        env, fault, traced = observe(text, spaces[mask])
        assert type(fault) is NameError and fault.name == 'classmethod' and not traced and 'a' not in env
        if int(key.split(':')[0]) >= 4:
            assert 'compiler' in row, row
        else:
            BASE['agree'](row)
            assert all('nameError "classmethod"' in view for view in (row['seeded'], row['ordinary']['completion'])), row
            assert row['globals']['a'] is None and not row['receipts'], row
            assert not row['ordinary']['entries'] and not row['ordinary']['resumes'], row
            assert len(row['heap']) == int(mask.startswith('stock')), row
    print('Exact actual pin: +14 admissions at lines 2–3, all missing-decorator faults; 21 later compiler refusals, no whole gain')
    return {'hashes': hashes, 'observations': rows}


def callable_controls(prefix, spaces):
    # A supplied *user* decorator, explicitly not stock classmethod. Exercise
    # the real linked call into the exact, still-unpublished source target.
    control = '''def classmethod(fn):
 global saved, seen, marker
 saved = fn
 seen = a
 marker = 1
 fn(ARG)
 marker = 2
 return fn
a = 7
marker = 0
'''
    variants = {'same': 'int', 'different': 'float', 'missing_rhs': 'float', 'outside_profile': 'a'}
    jobs = [(f'supplied:{kind}:{mask}', mask, control.replace('ARG', operand) + prefix)
            for mask in spaces for kind, operand in variants.items()]
    rows = BASE['model'](jobs)
    for tag, mask, text in jobs:
        _, kind, _ = tag.split(':')
        values = {'float': float}
        if kind != 'missing_rhs':
            values['int'] = int
        env, error, traced = observe(text, spaces[mask], supplied=values)
        row = rows[tag]
        BASE['agree'](row)
        assert [code.co_name for code, _ in traced] == ['classmethod', 'a'], traced
        assert traced[0][1]['fn'] is env['saved'] and traced[1][0] is env['saved'].__code__
        assert traced[1][1]['x'] is (7 if kind == 'outside_profile' else values[variants[kind]])
        assert row['ordinary']['entries'] == [0, 1] and env['seen'] == row['globals']['seen'] == 7, row
        assert row['globals']['saved'] == {'code': 1, 'cells': [], 'closure': None}, row
        assert len(row['heap']) == int(mask.startswith('stock')), row
        ordinary, seeded = row['ordinary']['completion'], row['seeded']
        if kind == 'same':
            assert error is None and ordinary.endswith('.normal') and seeded == 'Except.ok ()', row
            assert env['a'] is env['saved'] and row['globals']['a'] == row['globals']['saved'], row
            assert env['marker'] == row['globals']['marker'] == 2, row
            assert [name for name, _ in row['receipts']] == ['classmethod'], row
            assert 'key := 1' in row['receipts'][0][1] and len(row['ordinary']['resumes']) == 2, row
        else:
            assert env['a'] == row['globals']['a'] == 7 and env['marker'] == row['globals']['marker'] == 1, row
            if kind == 'outside_profile':
                assert type(error) is AssertionError and all('unsupportedStockClassReceiver' in v for v in (ordinary, seeded)), row
                assert not row['receipts'], row
            else:
                if kind == 'different':
                    assert type(error) is AssertionError and all('assertionError' in v for v in (ordinary, seeded)), row
                else:
                    assert type(error) is NameError and error.name == 'int', error
                    assert all('nameError "int"' in v for v in (ordinary, seeded)), row
                assert [name for name, _ in row['receipts']] == ['classmethod'], row
                assert 'Except.error' in row['receipts'][0][1], row
    print('Separate supplied linked-call controls: seven normals, 14 delivered faults, seven model refusals')
    return rows


def descriptor_oracle(text, spaces):
    # CPython only: retain the original source and supply real stock
    # bindings, independently of the user-callable control above.
    for initial in spaces.values():
        env, error, traced = observe(text, initial, supplied={'classmethod': classmethod})
        assert type(error) is NameError and error.name == 'int' and not traced
        assert type(env['a']) is classmethod
        env, error, traced = observe(text, initial, supplied={'classmethod': classmethod, 'int': int})
        descriptor = env['a']
        assert error is None and type(descriptor) is classmethod and len(traced) == 3
        assert all(code is descriptor.__func__.__code__ and locals_['x'] is int for code, locals_ in traced)
        for actual, owner in ((5, int), (5, None), (None, int)):
            method = descriptor.__get__(actual, owner)
            assert method.__self__ is int and method.__func__ is descriptor.__func__
    print('Separate stock descriptor oracle (CPython only): seven line-4 lookup faults, seven normals with three exact receiver entries each')


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    spaces, _ = BASE['FIXED']['namespaces'](args.corpus)
    raw = (args.corpus / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA and len(raw.splitlines()) == 6
    actual = pinned(raw, spaces)
    separate = callable_controls(b''.join(raw.splitlines(keepends=True)[:2]).decode('ascii'), spaces)
    descriptor_oracle(raw.decode('ascii'), spaces)
    if args.output:
        args.output.write_text(json.dumps(dict(actual=actual, controls=separate), indent=2) + '\n')


if __name__ == '__main__':
    main()
