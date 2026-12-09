#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay an independent live module deletion across the seven actual recipes."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

META = runpy.run_path(str(Path(__file__).with_name('check-python-function-module.py')))
PREV = META['PREV']
CAPTURED = META['CAPTURED']
LEAN = META['LEAN'].replace('"retained", "__name__"', '"retained", "__name__", "current", "f"').replace(
    'let session := { (Seeded.callbackSession space heap) with globals := Seeded.generatorGlobals space context }',
    'let session := Seeded.moduleSession space context').replace(
    '("completion", toJson (reprStr completion)), ("entries", toJson entries),',
    '''("completion", toJson (reprStr completion)), ("entries", toJson entries),
      ("moduleKey", toJson (session.moduleGlobals.any (fun space => space.contains "__name__"))),''').replace(
    '("heap", cells reached.heap), ("globals", bindings reached.heap',
    '''("heap", cells reached.heap), ("moduleKey", toJson
        ((Core.Module.SeededCall.lookupBinding reached.residual.moduleGlobals "__name__").isSome)),
      ("globals", bindings reached.heap''').replace(
    '''    let key name : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)
    let (object, heap) := if captured then Core.Closure.Heap.empty.allocate (.namespaceDictionaryData
      [(key "__name__", .atom (.text (Core.Text.ofString "builtins"))), (key "__build_class__", .buildClass)])''',
    '''    let missing := tag.startsWith "explicit:captured-miss:"
    let space := if tag.startsWith "explicit:opaque:" then
      space.bindGlobal "__name__" (.listObject ⟨0, []⟩) else space
    let space := if missing then
      { space with builtins := ("__name__", .text (Core.Text.ofString "ambient")) :: space.builtins }
      else space
    let key name : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)
    let items : List Core.Module.Dictionary.NamespaceEntry :=
      [(key "__name__", .atom (.text (Core.Text.ofString "builtins"))), (key "__build_class__", .buildClass)]
    let items := items.filter (fun (name, _) => !missing || name != key "__name__")
    let (object, heap) := if captured then Core.Closure.Heap.empty.allocate (.namespaceDictionaryData items)''').replace(
    '    let start := State.ready session compiled.instructions',
    '''    let heap := if tag.startsWith "explicit:changed:" then
      let entries : List Core.Module.Dictionary.NamespaceEntry :=
        [(key "__name__", .atom (.text (Core.Text.ofString "changed"))), (key "__build_class__", .buildClass)]
      (heap.write object (.namespaceDictionaryData entries)).getD heap
      else heap
    let start := State.ready { session with heap } compiled.instructions''')

MUTABLE = '''d = {"mark": 1}
__name__ = d
def f(): pass
alias = f
del __name__
def get(): return alias
result = get()
d["mark"] = 7
saved = result.__module__
def b(): pass
assert b.__module__ is None
marker = 8
current = __name__
marker = 9
'''
MISSING = 'marker = 1\ndel __name__\nmarker = 99\n'
FALLBACK = 'marker = 1\ndel __name__\ncurrent = __name__\nmarker = 2\n'
OPAQUE_READ = 'marker = 1\ncurrent = __name__\ndel __name__\nmarker = 2\n'
REPEAT = '__name__ = 1\ndel __name__\nmarker = 4\ndel __name__\nmarker = 99\n'
REACHED = '''def change():
 global __name__
 __name__ = 4
change()
del __name__
def f(): pass
assert f.__module__ is None
marker = 9
'''
UNRELATED = 'marker = 1\nmarker = 3\ndel marker\nx = marker\nx = 99\n'
REBIND = '''__name__ = 1
del __name__
__name__ = 2
current = __name__
def b(): pass
saved = b.__module__
marker = 3
'''


def model(jobs):
    CAPTURED['model'].__globals__['LEAN'] = LEAN
    return CAPTURED['model'](jobs)


def controls(spaces):
    jobs = [(f'control:{label}:{mask}', mask, text) for label, text in
            [('mutable', MUTABLE), ('missing', MISSING), ('repeat', REPEAT), ('reached', REACHED),
             ('other', UNRELATED), ('rebind', REBIND)]
            for mask in spaces]
    jobs += [(f'explicit:{label}:{mask}', mask, text)
             for label, text in [('absent', MISSING), ('opaque', FALLBACK), ('captured-miss', FALLBACK),
                                 ('changed', FALLBACK), ('opaque:read', OPAQUE_READ)]
             for mask in spaces if mask.startswith('stock')]
    rows = model(jobs)
    for tag, mask, text in jobs:
        row = rows[tag]
        META['agree'](row)
        initial = dict(spaces[mask], __builtins__=dict(spaces[mask]['__builtins__']))
        if tag.startswith('explicit:absent:'):
            del initial['__name__']
        elif tag.startswith('explicit:opaque:'):
            initial['__name__'] = []
        elif tag.startswith('explicit:captured-miss:'):
            del initial['__builtins__']['__name__']
        elif tag.startswith('explicit:changed:'):
            initial['__builtins__']['__name__'] = 'changed'
        env, fault, calls, resumes = PREV['cpython'](text, initial)
        if text == OPAQUE_READ:
            assert fault is None and env['current'] is initial['__name__'] and env['marker'] == 2
            assert 'unsupportedPreparedCall' in row['ordinary']['completion'] and 'unsupported' in row['seeded'], row
            assert row['moduleKey'] and row['ordinary']['moduleKey'] and row['globals']['marker'] == 1, row
            assert row['globals']['current'] is None and not row['receipts'] and not row['ordinary']['entries'], row
            continue
        assert ('__name__' in env) == (text == REBIND or (text == UNRELATED and mask.startswith('stock')))
        assert row['moduleKey'] == row['ordinary']['moduleKey'] == ('__name__' in env), row
        assert env['__builtins__'] == initial['__builtins__']
        if fault is None:
            assert PREV['normal'](row), row
        else:
            assert type(fault) is NameError, (tag, fault)
            assert all(f'nameError "{fault.name}"' in report for report in PREV['completion'](row)), row
        actual = row['globals']
        assert actual['marker'] == env.get('marker'), row
        if text == MUTABLE:
            assert env['result'] is env['alias'] is resumes[0][1]
            assert env['saved'] is env['d'] and env['d'] == {'mark': 7} and env['b'].__module__ is None
            assert actual['saved'] == actual['d'] == META['saved'](row, 'alias'), row
            assert row['heap'][actual['d']['dict']] == [['mark', 7]], row
            assert actual['alias'] == actual['result'] == row['ordinary']['resumes'][0], row
            assert META['saved'](row, 'b') == 'None' and actual['current'] == env.get('current'), row
            assert [label for label, _ in row['receipts']] == ['get'], row
        elif text == REACHED:
            assert [label for label, _ in calls] == ['change'] and META['saved'](row, 'f') == 'None', row
            assert row['ordinary']['entries'] == [0] and [label for label, _ in row['receipts']] == ['change'], row
        elif text == REBIND:
            assert env['b'].__module__ == env['current'] == 2
            assert actual['__name__'] == actual['current'] == actual['saved'] == META['saved'](row, 'b') == 2, row
            assert not calls and not resumes and not row['receipts'] and not row['ordinary']['entries'], row
        else:
            assert not calls and not resumes and not row['receipts'] and not row['ordinary']['entries'], row
            assert len(row['heap']) == int(mask.startswith('stock')), row
            if text == UNRELATED:
                assert actual['x'] is None and fault.name == 'marker', row
            if text == FALLBACK:
                assert actual['current'] == env.get('current'), row
    print('62 deletion controls: missing and opaque keys, changed and missing captured values, repeat, rebind, and retained references')
    return rows


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    spaces, _ = CAPTURED['FIXED']['namespaces'](args.corpus)
    raw = (args.corpus / META['PIN']).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == META['SHA'] and len(raw.splitlines()) == 5
    META['physical'].__globals__['model'] = model
    data = {'physical': META['physical'](raw, spaces, deletion=True), 'controls': controls(spaces)}
    if args.output:
        args.output.write_text(json.dumps(data, indent=2) + '\n')


if __name__ == '__main__':
    main()
