#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare the checked module-attribute projection against CPython 3.13.5."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

PREV = runpy.run_path(str(Path(__file__).with_name('check-python-returned-receiver-store.py')))
CAPTURED = PREV['CAPTURED']
PIN = 'tests/python/programs/original/k-python/programs/testfunctions13.py'
SHA = 'df0ca06939fb172fba390ae5ff7a90e6ec23267e44d73db84f7c7ab5e0479756'
LEAN = PREV['LEAN'].replace('"A", "rhs", "replacement"',
    '"a", "b", "d", "x", "seen", "saved", "old", "target", "retained", "__name__"').replace(
    '| .function fn => Json.mkObj [', '''| .none => toJson ("None" : String)
  | .text text => toJson (String.ofList (text.points.map (Char.ofNat ∘ UInt32.toNat)))
  | .function fn => Json.mkObj [("moduleSlot", toJson (fn.moduleSlot.map (·.address))),''').replace(
    '    let captured := mask.startsWith "stock"', '''    let captured := mask.startsWith "stock"
    let space := if tag.startsWith "explicit:absent:" then
      { space with moduleGlobals := space.moduleGlobals.filter (fun (name, _) => name != "__name__") }
      else space''').replace(
    '| .resume (.ok (.int n)) => some (toJson n)', '''| .resume (.ok (.int n)) => some (toJson n)
        | .resume (.ok (.function fn)) => some (describe session.heap (.function fn))''')


def model(jobs):
    CAPTURED['model'].__globals__['LEAN'] = LEAN
    return CAPTURED['model'](jobs)


def agree(row):
    CAPTURED['agree'](row)


def saved(row, name):
    function = row['globals'][name]
    assert function['moduleSlot'] is not None, row
    return row['heap'][function['moduleSlot']]


def physical(raw, spaces, *, deletion=False):
    lines = raw.splitlines(keepends=True)
    prefixes = [b''.join(lines[:n]) for n in range(1, len(lines) + 1)]
    hashes = [hashlib.sha256(prefix).hexdigest() for prefix in prefixes]
    jobs = [(f'pin:{n}:{mask}', mask, prefix.decode('ascii'))
            for n, prefix in enumerate(prefixes if deletion else prefixes[:2], 1) for mask in spaces]
    rows = model(jobs)
    for tag, mask, text in jobs:
        n = int(tag.split(':')[1])
        row = rows[tag]
        env, fault, calls, _ = PREV['cpython'](text, spaces[mask])
        stock = mask.startswith('stock')
        assert not calls and (env['a'].__module__ == ('__main__' if stock else None))
        assert (type(fault) is AssertionError) == (n >= 2 and not stock)
        if n >= 3:
            if stock:
                assert '__name__' not in env and env['__builtins__']['__name__'] == 'builtins'
                if n >= 4:
                    assert env['b'].__module__ is None
            assert deletion
        agree(row)
        assert not row['ordinary']['entries'] and not row['ordinary']['resumes'] and not row['receipts'], row
        if n == 1:
            assert PREV['normal'](row) and row['globals']['a']['moduleSlot'] is None, row
            continue
        assert saved(row, 'a') == ('__main__' if stock else 'None'), row
        assert PREV['normal'](row) if stock else all('assertionError' in s for s in PREV['completion'](row)), row
        if deletion and n >= 3:
            assert not row['moduleKey'] and not row['ordinary']['moduleKey'], row
            if stock:
                assert row['globals']['__name__'] == 'builtins', row
            if n >= 4 and stock:
                assert saved(row, 'b') == 'None', row
            else:
                assert row['globals']['b'] is None, row
    if deletion:
        print('Physical prefixes: 35 admissions (23 normals, 12 delivered assertions), four actual stock whole normals')
    else:
        print('Metadata prefixes 1–2: 14 admissions (11 normals, three assertions)')
    return {'hashes': hashes, 'rows': rows}


ALIAS = '''d = {"mark": 1}
__name__ = d
def f(): pass
alias = f
def get(): return alias
result = get()
__name__ = 9
f = 3
d["mark"] = 7
saved = result.__module__
old = alias.__module__
def b(): pass
x = b.__module__
'''
ABSENT = '''def f(): pass
__name__ = 9
assert f.__module__ is None
'''
TIMING = '''target = 1
def choose():
 global __name__
 __name__ = 4
 return decorate
def decorate(fn):
 global __name__, seen, retained
 seen = target
 retained = fn
 __name__ = 6
 return fn
@choose()
def target(x=3):
 return x
saved = target.__module__
old = retained.__module__
'''
DYNAMIC = TIMING.replace('@choose()\ndef target(x=3):', '''def default():
 global __name__
 __name__ = 5
 return 3
@choose()
def target(x=default()):''')


def controls(spaces):
    jobs = [(f'control:{label}:{mask}', mask, source)
            for label, source in [('alias', ALIAS), ('phase', TIMING), ('dynamic-default-boundary', DYNAMIC)]
            for mask in spaces]
    jobs += [(f'explicit:absent:{mask}', mask, ABSENT) for mask in spaces if mask.startswith('stock')]
    rows = model(jobs)
    for tag, mask, text in jobs:
        row = rows[tag]
        initial = dict(spaces[mask])
        if tag.startswith('explicit:absent:'):
            del initial['__name__']
        env, fault, calls, resumes = PREV['cpython'](text, initial)
        assert fault is None, (tag, fault)
        if text == DYNAMIC:
            assert [name for name, _ in calls] == ['choose', 'default', 'decorate']
            assert env['saved'] == env['old'] == 5 and env['__name__'] == 6 and env['seen'] == 1
            assert 'compiler' in row, row  # Effectful defaults are not admitted by this profile.
            continue
        agree(row)
        assert PREV['normal'](row), (tag, row)
        globals_ = row['globals']
        if text == ALIAS:
            assert env['saved'] is env['old'] is env['d'] and env['d'] == {'mark': 7}
            assert env['alias'] is env['result'] is resumes[0][1] and env['f'] == 3
            assert globals_['alias'] == globals_['result'] == row['ordinary']['resumes'][0], row
            assert globals_['saved'] == globals_['old'] == globals_['d'] == saved(row, 'alias'), row
            assert row['heap'][globals_['d']['dict']] == [['mark', 7]], row
            assert row['ordinary']['entries'] == [1] and [name for name, _ in row['receipts']] == ['get'], row
            assert saved(row, 'b') == globals_['x'] == env['b'].__module__ == 9, row
        elif text == TIMING:
            assert [name for name, _ in calls] == ['choose', 'decorate']
            assert env['target'] is env['retained'] and env['seen'] == 1 and env['__name__'] == 6
            assert env['target'].__defaults__ == (3,) and env['saved'] == env['old'] == 4
            assert globals_['seen'] == 1 and globals_['__name__'] == 6 and globals_['target'] == globals_['retained'], row
            assert globals_['saved'] == globals_['old'] == saved(row, 'target') == 4, row
            assert row['ordinary']['entries'] == [0, 1] and row['ordinary']['resumes'][1] == globals_['target'], row
            # Receipts use the saved operand's source label, not the returned callee's name.
            assert [label for label, _ in row['receipts']] == ['choose', 'choose'], row
        else:
            assert '__name__' in initial['__builtins__'] and env['f'].__module__ is None
            assert saved(row, 'f') == 'None' and globals_['__name__'] == 9 and not row['receipts'], row
    print('18 controls agree: live mutable alias/linked return, literal defaults with real decorators, globals-only lookup')
    print('Effectful default timing: seven CPython normals; seven Lean compile refusals, not executions')
    return rows


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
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
