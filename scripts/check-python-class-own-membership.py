#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check a nonescaping own namespace and literal assertion messages against CPython."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

PROXY = runpy.run_path(str(Path(__file__).with_name('check-python-proxy-membership.py')))
PIN = 'tests/python/programs/original/lambda-py/python-reference/dict/dict-attribute.py'
SHA = 'cf92b75c9258732313f040ca25563898ecfe900362411c7b800285d4a37c5324'
LEAN = PROXY['LEAN'].replace('"C", "A", "T", "Meta"', '"C", "Parent", "Child", "Meta"').replace(
    '{ (Seeded.callbackSession space heap) with globals := Seeded.generatorGlobals space context }',
    'Seeded.moduleSession space context').replace(
    '    Json.mkObj [("completion", toJson (reprStr completion)), ("entries", toJson entries),',
    '''    let message := match completion with
      | .raised (.raisedInstance (.message .assertionError payload)) => some (payload.points.map UInt32.toNat)
      | _ => none
    Json.mkObj [("completion", toJson (reprStr completion)), ("entries", toJson entries), ("message", toJson message),''').replace(
    '    return Json.mkObj [\n      ("proxyKeys",',
    '''    let message := match reached.completion with
      | .error (.raised (.runtime (.raisedInstance (.message .assertionError payload)))) => some (payload.points.map UInt32.toNat)
      | _ => none
    return Json.mkObj [("message", toJson message),
      ("proxyKeys",''')
BASE = PROXY['BASE']


def model(jobs):
    PROXY['CAPTURED']['model'].__globals__['LEAN'] = LEAN
    return PROXY['CAPTURED']['model'](jobs)


def physical(text, spaces):
    lines = text.splitlines(keepends=True)
    prefixes = [b''.join(lines[:n]) for n in range(1, len(lines) + 1)]
    for count, prefix in enumerate(prefixes[:2], 1):
        try:
            compile(prefix, PIN, 'exec', dont_inherit=True)
        except SyntaxError as error:
            assert error.lineno == count
        else:
            raise AssertionError((count, prefix))
    jobs = [(f'{count}:{mask}', mask, prefix.decode('ascii'))
            for count, prefix in enumerate(prefixes[2:6], 3) for mask in spaces]
    rows = model(jobs)
    for label, mask, source in jobs:
        count = int(label.split(':')[0])
        row = rows[label]
        env, fault, calls, reached = PROXY['cpython'](source, spaces[mask])
        if mask.startswith('stock'):
            assert fault is None and list(env['C'].__dict__).count('__init__') == 1
            assert calls == ['C']
            assert reached == ([1, 5] if count >= 5 else [1])
        else:
            assert not calls and reached == [1] and 'C' not in env
            assert type(fault) is NameError and str(fault) == '__build_class__ not found'
        PROXY['common'](row)
        if mask.startswith('stock'):
            assert BASE['normal'](row) and row['globals']['C'] == {'class': 1, 'name': 'C', 'live': True}, row
            assert len(row['heap']) == 2, row
        else:
            PROXY['builder_missing'](row, fault)
        assert row == rows[f'3:{mask}'], row
    print('Own-class prefixes 5–6 add 14 admissions (eight normals, six missing-builder faults)')
    return {'hashes': [hashlib.sha256(source).hexdigest() for source in prefixes], 'rows': rows}


OWN = '''class Parent:
 inherited = 1
class Child(Parent):
 owned = 2
alias = Child
Child = 3
marker = 4
'''
UNOWNED = 'not owned: Ω'
CONTROLS = {
    'own': OWN + 'assert "owned" in alias.__dict__, "skip"\nassert "inherited" not in alias.__dict__\nmarker = 5\n',
    'inherited': OWN + f'assert "inherited" in alias.__dict__, "{UNOWNED}"\nmarker = 99\n',
    'negative': OWN + 'assert "owned" not in alias.__dict__, ""\nmarker = 99\n',
    'missing': 'marker = 4\nassert "owned" not in Unbound.__dict__, "unreached"\nmarker = 99\n',
    'wrong': 'marker = 4\nC = 7\nassert "owned" not in C.__dict__, "unreached"\nmarker = 99\n',
    'generated': 'class C: pass\nmarker = 4\nassert "__module__" in C.__dict__\nmarker = 5\n',
    'metaclass': 'class Meta(type): pass\nclass C(metaclass=Meta): pass\nmarker = 4\nassert "own" not in C.__dict__\nmarker = 5\n',
    'dynamic': 'class C:\n owned = 2\nassert "owned" in C.__dict__, Unbound\n',
}


def controls(spaces):
    jobs = [(f'{"supplied" if name == "metaclass" else "control"}:{name}:{mask}', mask, source)
            for name, source in CONTROLS.items() for mask in spaces]
    rows = model(jobs)
    for label, mask, source in jobs:
        _, name, _ = label.split(':')
        row = rows[label]
        env, fault, calls, _ = PROXY['cpython'](source, spaces[mask], supplied=(name == 'metaclass'))
        if name == 'dynamic':
            assert 'assertionMessage' in row['compiler'], row
            assert (fault is None) == mask.startswith('stock')
            continue
        PROXY['common'](row)
        if name not in ('wrong', 'missing') and not mask.startswith('stock'):
            PROXY['builder_missing'](row, fault)
            assert not calls and row['globals']['marker'] is None, row
            continue
        ordinary, seeded = row['ordinary'], row['seeded']
        if name in ('wrong', 'generated', 'metaclass'):
            assert (type(fault) is AttributeError if name == 'wrong' else fault is None)
            assert 'unsupportedPreparedCall' in ordinary['completion'] and 'unsupported' in seeded, row
            assert row['globals']['marker'] == 4 and row['message'] is ordinary['message'] is None, row
        elif name == 'missing':
            assert type(fault) is NameError and fault.name == 'Unbound' and not calls
            assert all('nameError "Unbound"' in report for report in BASE['completions'](row)), row
            assert row['globals']['marker'] == 4 and row['message'] is ordinary['message'] is None, row
        else:
            assert calls == ['Parent', 'Child']
            assert row['globals']['alias'] == {'class': 2, 'name': 'Child', 'live': True}, row
            assert row['globals']['Child'] == 3 and len(row['heap']) == 3, row
            if name == 'own':
                assert fault is None and BASE['normal'](row) and row['globals']['marker'] == 5, row
                assert row['message'] is ordinary['message'] is None, row
            else:
                expected = UNOWNED if name == 'inherited' else ''
                assert type(fault) is AssertionError and fault.args == (expected,)
                assert row['message'] == ordinary['message'] == list(map(ord, expected)), row
                assert row['globals']['marker'] == 4, row
    print('56 own namespace controls: own vs inherited, alias/rebind, literal payload, first faults, and guarded refusals')
    return rows


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    raw = (args.corpus / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA and len(raw.splitlines()) == 8
    spaces, _ = PROXY['CAPTURED']['FIXED']['namespaces'](args.corpus)
    data = {'physical': physical(raw, spaces), 'controls': controls(spaces)}
    if args.output:
        args.output.write_text(json.dumps(data, indent=2) + '\n')


if __name__ == '__main__':
    main()
