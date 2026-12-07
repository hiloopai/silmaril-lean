#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay checked classmethod wrapping; explicit descriptor calls are CPython-only."""

import argparse
import dis
import hashlib
import json
from pathlib import Path
import runpy
import sys

IDENTITY = runpy.run_path(str(Path(__file__).with_name('check-python-class-value-identity.py')))
BASE, PIN, SHA = (IDENTITY[name] for name in ('BASE', 'PIN', 'SHA'))
# Add bindings only to labelled supplied runs, not to the seven recipes.
LEAN = IDENTITY['LEAN'].replace('"seen", "int", "float"', '"seen", "int", "float", "b", "wrap"').replace(
    '    let captured := mask.startsWith "stock"', '''    let space := if tag.startsWith "wrapper:pin:" then
      space.bindGlobal "classmethod" (.builtin .classMethod)
      else if tag.startsWith "wrapper:control:" then space.bindGlobal "wrap" (.builtin .classMethod)
      else space
    let captured := mask.startsWith "stock"''').replace(
    '  | .function fn => Json.mkObj', '''  | .classMethod wrapper => Json.mkObj [("wrapper", toJson wrapper.identity.address),
      ("function", toJson (Core.Closure.ClassMethod.wrapped? heap wrapper |>.map fun fn =>
        [toJson fn.code.key, toJson (fn.captures.toArray.toList.map (·.address)),
         toJson (fn.closureTuple.map (·.address))]))]
  | .function fn => Json.mkObj''')


def model(cases):
    BASE['model'].__globals__['LEAN'] = LEAN
    return BASE['model'](cases)


def wrapper(row, name, address, fn, cells=(), closure=None):
    expected = dict(wrapper=address, function=[fn, list(cells), closure])
    assert row['globals'][name] == expected and row['heap'][address] == expected, row


def supplied_prefixes(raw, spaces):
    lines = raw.splitlines(keepends=True)
    sources = {n: b''.join(lines[:n]).decode('ascii') for n in range(2, 7)}
    jobs = [(f'wrapper:pin:{n}:{mask}', mask, text) for n, text in sources.items() for mask in spaces]
    rows = model(jobs)
    for tag, mask, text in jobs:
        n = int(tag.split(':')[2])
        row = rows[tag]
        # With only the constructor, the wrapper is published but there is
        # never a Python body entry, even after reaching the __get__ lookup.
        env, fault, entries = IDENTITY['observe'](text, spaces[mask], supplied={'classmethod': classmethod})
        assert type(env['a']) is classmethod and not entries, (n, mask, env, fault, entries)
        assert env['a'].__func__.__name__ == 'a'
        BASE['agree'](row)
        assert not row['ordinary']['entries'] and not row['ordinary']['resumes'] and not row['receipts'], row
        captured = int(mask.startswith('stock'))
        assert len(row['heap']) == captured + 1, row
        wrapper(row, 'a', captured, 0)
        if n < 4:
            assert fault is None and row['seeded'] == 'Except.ok ()', row
            assert row['ordinary']['completion'].endswith('.normal'), row
        else:
            assert type(fault) is NameError and fault.name == 'int', fault
            assert all('nameError "int"' in view for view in (row['seeded'], row['ordinary']['completion'])), row
            code = compile(text, PIN, 'exec', dont_inherit=True)
            # No interpretation of bytecode in Lean: the CPython oracle
            # checks the physical lines' attribute/read/call phase ordering.
            for line in range(4, n + 1):
                ops = [i for i in dis.get_instructions(code) if i.positions.lineno == line]
                assert [i.opname for i in ops][:8] == [
                    'LOAD_NAME', 'LOAD_ATTR', 'LOAD_CONST', 'LOAD_CONST' if line == 5 else 'LOAD_NAME',
                    'CALL', 'PUSH_NULL', 'CALL', 'POP_TOP'], ops
                assert ops[0].argval == 'a' and ops[1].argval == '__get__' and [ops[k].arg for k in (4, 6)] == [2, 0]
            env, fault, entries = IDENTITY['observe'](text, spaces[mask], supplied={'classmethod': classmethod, 'int': int})
            descriptor = env['a']
            assert type(descriptor) is classmethod and fault is None and len(entries) == n - 3, entries
            assert all(code is descriptor.__func__.__code__ and loc['x'] is int for code, loc in entries), entries
            for receiver, owner in ((5, int), (5, None), (None, int))[:n - 3]:
                bound = descriptor.__get__(receiver, owner)
                assert bound.__self__ is int and bound.__func__ is descriptor.__func__
    print('Constructor only: 14 normal prefixes, then 21 delivered missing-int faults; no linked body entries')
    return rows


CONTROLS = {
    'saved_capability': '''def keep(fn): return fn
def choose():
 global wrap, marker
 wrap = 7
 marker = 2
 return keep
marker = 1
@wrap
@choose()
def a(x): return x
''',
    'saved_wrapper': '''def keep(fn):
 global saved
 saved = fn
 return fn
@keep
@wrap
def a(x): return x
@wrap
def b(x): return x
''',
    'fresh_same_function': '''def retain(fn):
 global saved
 saved = fn
 return fn
def same(fn): return saved
@wrap
@retain
def a(x): return x
@wrap
@same
def b(x): return x
''',
    'retained_cells': '''def make(fn):
 def inner(): return fn
 return inner
@wrap
@make
def a(x): return x
''',
    'non_function': '''def bad(fn):
 global marker
 marker = 2
 return 7
a = 9
marker = 1
@wrap
@bad
def a(x): return x
''',
    'nullary_error': '''a = 9
marker = 1
@wrap()
def a(x): return x
marker = 2
''',
}


def effects(spaces):
    jobs = [(f'wrapper:control:{kind}:{mask}', mask, text) for kind, text in CONTROLS.items() for mask in spaces]
    rows = model(jobs)
    for tag, mask, text in jobs:
        kind = tag.split(':')[2]
        row = rows[tag]
        BASE['agree'](row)
        env, fault, traced = IDENTITY['observe'](text, spaces[mask], supplied={'wrap': classmethod})
        names = [code.co_name for code, _ in traced]
        captured = int(mask.startswith('stock'))
        ordinary = row['ordinary']
        receipts = [call[0] for call in row['receipts']]
        if kind == 'saved_capability':
            assert fault is None and names == ['choose', 'keep'] and type(env['a']) is classmethod
            assert env['marker'] == row['globals']['marker'] == 2 and env['wrap'] == row['globals']['wrap'] == 7
            # Receipts are keyed by the decorator operand, not the
            # Python name of the saved callable returned by its selector.
            assert ordinary['entries'] == [1, 0] and len(ordinary['resumes']) == 2 and receipts == ['choose', 'choose'], row
            assert row['seeded'] == 'Except.ok ()' and len(row['heap']) == captured + 1, row
            wrapper(row, 'a', captured, 2)
        elif kind == 'saved_wrapper':
            assert fault is None and names == ['keep'] and env['saved'] is env['a'] is traced[0][1]['fn']
            assert env['a'] is not env['b'] and env['a'].__func__ is not env['b'].__func__
            assert ordinary['entries'] == [0] and len(ordinary['resumes']) == 1 and receipts == names, row
            assert row['seeded'] == 'Except.ok ()' and len(row['heap']) == captured + 2, row
            wrapper(row, 'a', captured, 1)
            wrapper(row, 'b', captured + 1, 2)
            assert row['globals']['saved'] == row['globals']['a'], row
        elif kind == 'fresh_same_function':
            assert fault is None and names == ['retain', 'same'] and env['a'] is not env['b']
            assert env['a'].__func__ is env['b'].__func__ is env['saved'] is traced[0][1]['fn']
            assert ordinary['entries'] == [0, 1] and len(ordinary['resumes']) == 2 and receipts == names, row
            assert row['seeded'] == 'Except.ok ()' and len(row['heap']) == captured + 2, row
            wrapper(row, 'a', captured, 2)
            wrapper(row, 'b', captured + 1, 2)
        elif kind == 'retained_cells':
            assert fault is None and names == ['make'] and type(env['a']) is classmethod
            assert env['a'].__func__.__closure__[0].cell_contents is traced[0][1]['fn']
            assert row['seeded'] == 'Except.ok ()' and len(row['heap']) == captured + 3, row
            assert ordinary['entries'] == [0] and len(ordinary['resumes']) == 1 and receipts == names, row
            assert row['heap'][captured] == {'code': 2, 'cells': [], 'closure': None}, row
            assert row['heap'][captured + 1] == {'closureCells': [captured]}, row
            wrapper(row, 'a', captured + 2, 1, (captured,), captured + 1)
        elif kind == 'non_function':
            # CPython allows classmethod(7); this checked constructor
            # refuses it without allocating or performing the final store.
            assert fault is None and names == ['bad'] and env['a'].__func__ == 7
            assert env['marker'] == row['globals']['marker'] == 2 and row['globals']['a'] == 9, row
            assert row['seeded'].startswith('Except.error (') and row['seeded'].endswith('.ModuleFailure.unsupported)'), row
            assert ordinary['entries'] == [0] and ordinary['resumes'] == [7] and receipts == names, row
            assert 'unsupportedPreparedCall' in ordinary['completion'] and len(row['heap']) == captured, row
        else:
            assert type(fault) is TypeError and str(fault) == 'classmethod expected 1 argument, got 0'
            assert not names and env['a'] == row['globals']['a'] == 9 and env['marker'] == row['globals']['marker'] == 1
            assert not ordinary['entries'] and not ordinary['resumes'] and not receipts, row
            assert len(row['heap']) == captured and all('typeError' in value for value in (row['seeded'], ordinary['completion'])), row
    print('Separate phase controls: 28 normals, seven reached model refusals, seven delivered arity faults')
    return rows


def owner_controls():
    def target(owner):
        return owner

    desc = classmethod(target)
    sentinel = object()
    for actual, explicit, expected in ((5, float, float), (5, None, int), (None, int, int), (5, sentinel, sentinel)):
        bound = desc.__get__(actual, explicit)
        assert bound.__func__ is target and bound.__self__ is expected and bound() is expected
    try:
        desc.__get__(None, None)
    except TypeError as error:
        assert str(error) == '__get__(None, None) is invalid'
    else:
        raise AssertionError('invalid missing receiver/owner pair was accepted')


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    spaces, _ = BASE['FIXED']['namespaces'](args.corpus)
    raw = (args.corpus / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA and len(raw.splitlines()) == 6
    owner_controls()
    result = {'prefixes': supplied_prefixes(raw, spaces), 'effects': effects(spaces)}
    if args.output:
        args.output.write_text(json.dumps(result, indent=2) + '\n')


if __name__ == '__main__':
    main()
