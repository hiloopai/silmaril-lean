#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Verify a checked non-data descriptor before a numeric assertion's RHS."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-linked-descriptor.py')))
DOC, LEAN = BASE['DOC'], BASE['LEAN']
PIN = 'original/k-python/programs/testgetattr1.py'
DIGEST = '3facd53a8b6b947d81210d52bb9d3952903c5a9db8193084bf3f8cb7b45112a2'


def program(getter, rhs='return 5', setup='', tail=''):
    def indent(text):
        return ''.join(f'  {line}\n' for line in text.splitlines())
    return ('class A:\n def __get__(self, instance, owner):\n' + indent(getter) +
            'class B: y = A()\nb = B()\nx = 0\n' + setup + 'def c():\n' + indent(rhs) +
            'assert b.y == c()\n' + tail)


IDENTITY = 'assert self.__class__ is A and instance.__class__ is B and owner is B, (self, instance, owner)\n'
REBIND = 'class D: pass\nsaved = B\nB = D\n'
CONTROLS = {
    'identity-only': program(IDENTITY + 'return 5'),
    'tuple-fault': program(IDENTITY + 'return 5', setup=REBIND),
    'payload-lazy': program(IDENTITY.replace('(self, instance, owner)', '(absent, instance)') + 'return 5'),
    'payload-fault': program(IDENTITY.replace('(self, instance, owner)', '(absent, instance)') + 'return 5',
                             setup=REBIND),
    'earlier-test-fault': program('assert self.__class__ is missing and owner is B, (absent, instance)\nreturn 5'),
    'skips-later-test': program('assert self.__class__ is B and owner is missing, (self, instance, owner)\nreturn 5'),
    'old-owner': program('assert self.__class__ is A and instance.__class__ is saved and owner is saved, '
                         '(self, instance, owner)\nreturn 5', setup=REBIND),
    'own-shadow': program("instance.__dict__ = {'y': 5}\nreturn 5", tail='assert b.y == 5\n'),
    'saved-return': program('global x\nx += 1\nreturn 5',
                            'global x\nx += 2\nB.y = 9\nreturn 5', tail='assert b.y == 9\n'),
    'left-fault': program('global x\nx += 1\nself.z = 8\nassert False\nreturn 5',
                          'global x\nx += 2\nreturn 5'),
    'right-fault': program('global x\nx += 1\nreturn 5', 'global x\nx += 2\nassert False'),
    'numeric-mismatch': program('return 3'),
    'unknown-slot': ('class A:\n def __set__(self, instance, value): pass\n'
                     'class D:\n def __get__(self, instance, owner): return 8\n'
                     'class B: y = A()\nb = B()\nclass P: pass\n'
                     "def shadow():\n b.__dict__ = {'y': 5}\n return 0\nP.k = shadow()\n"
                     'def c(): return 5\nassert b.y == c()\n'),
}


def oracle(source, label, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, label, 'exec', dont_inherit=True)
    entries, deliveries, returns, events, ids = [], [], [], [], {}
    fault = None

    def key(value):
        return ids.setdefault(id(value), (len(ids), value))[0]

    def trace(frame, event, value):
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        name = frame.f_code.co_name
        if frame.f_code.co_filename == label and name in ('__get__', 'c'):
            if event == 'call':
                entries.append(name)
                if name == '__get__':
                    local = frame.f_locals
                    events.append([key(local[k]) for k in ('self', 'instance', 'owner')])
            elif event == 'return':
                returns.append(value)
        return trace

    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        exec(code, env)
    except Exception as exc:
        fault = {'type':type(exc).__name__, 'name':getattr(exc, 'name', None),
                 'builder':str(exc) == '__build_class__ not found', 'payload':None}
        if type(exc) is AssertionError and len(exc.args) == 1 and type(exc.args[0]) is tuple:
            fault['payload'] = [key(v) for v in exc.args[0]]
    finally:
        sys.settrace(previous)
    b = env.get('b')
    owner = env.get('saved', env.get('B'))
    member = None if not isinstance(owner, type) else vars(owner).get('x' if label.startswith('pin:') else 'y')
    return dict(fault=fault, deliveries=deliveries, entries=entries, returns=returns, arguments=events,
                receiver=key(b) if b is not None else None, owner=key(owner) if isinstance(owner,type) else None,
                member=key(member) if member is not None and type(member) is not int else None,
                member_fields=None if member is None or type(member) is int else list(map(list,vars(member).items())),
                own=None if b is None else list(map(list,vars(b).items())), x=env.get('x'))


def verify(label, row, actual):
    assert 'compiler' not in row, (label, row)
    fault = actual['fault']
    ordinary = row['ordinary']
    assert ordinary == row['finite'] and row['globals'] == ordinary['globals'] and row['heap'] == ordinary['heap'], label
    assert row['suites'] == row['ordinarySuites'] == row['finiteSuites'], label
    completions = DOC['ATTR']['BASE']['completions'](row)
    rejected = label.startswith('unknown-slot/') and not fault
    if fault:
        token = ('missingBuildClass' if fault['builder'] else 'assertionObjectTuple' if fault['payload'] is not None
                 else 'assertionError' if fault['type'] == 'AssertionError' else f'nameError "{fault["name"]}"')
        assert all(token in s for s in completions), (label, fault, completions)
    elif rejected:
        assert 'unsupportedClass' in completions[0] and completions[1].endswith('ModuleFailure.unsupported)'), (
            label, completions)
        assert actual['entries'] == ['c']
    else:
        assert DOC['ATTR']['BASE']['normal'](row), (label, completions)
    actual_entries = [] if rejected else actual['entries']
    receipts = [(name, result) for name,result in row['receipts'] if name in ('__get__', 'c')]
    assert [name for name,_ in receipts] == actual_entries, (label, receipts, actual)
    extra_entry = int(rejected)  # `shadow` itself did enter and install the own field.
    assert len(ordinary['entries']) == len(ordinary['resumes']) == len(actual_entries) + extra_entry, (label, ordinary, actual)
    for (name,result), wanted in zip(receipts, actual['returns'], strict=not rejected):
        if wanted is not None:
            assert f'.Value.int {wanted})' in result, (label, name, result)
        else:
            assert 'Except.error' in result, (label, name, result)
    assert row['globals']['x'] == actual['x'], label
    if (b := row['globals']['b']) is not None:
        assert b['live'] and row['heap'][b['dict']] == actual['own'], (label, b, actual)
        owner = row['suites'].get('saved', row['suites'].get('B'))
        assert b['class'] == owner['identity'], (label, owner, b)
        member = dict(owner['fields'])['x' if label.startswith('pin:') else 'y']
        if isinstance(member,dict):
            assert member['fields'] == actual['member_fields'], (label, member, actual)
        if '__get__' in actual_entries:
            assert len(actual['arguments']) == 1
            assert actual['arguments'][0][1:] == [actual[k] for k in ('receiver','owner')], (label, actual)
            if actual['member'] is not None:
                assert actual['arguments'][0][0] == actual['member'], (label, actual)
            got = row['globals']['A']['method'][1][0]
            assert ordinary['entries'][0] == got, (label, ordinary, got)
            if fault and fault['payload']:
                assert fault['payload'] == actual['arguments'][0], (label, fault, actual)
                receipt = receipts[0][1]
                _, members = receipt.split('members :=', 1)
                instance_ids = [int(m) for m in re.findall(r'identity := \{ address := (\d+) \}', members)]
                class_ids = [int(m) for m in re.findall(r'\.classRef \{ address := (\d+) \}', members)]
                assert '.assertionObjectTuple' in receipt and instance_ids == [member['identity'],b['instance']], (label, receipt)
                assert class_ids == [owner['identity']], (label, receipt)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3,13,5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--observe-only', action='store_true')
    args = parser.parse_args()
    raw = (args.corpus/'tests/python/programs'/PIN).read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    sources, prefixes, incomplete = {}, {}, []
    for n in range(1,len(raw.splitlines())+1):
        tag, prefix = f'pin:{n}', b''.join(raw.splitlines(keepends=True)[:n])
        prefixes[tag] = sha256(prefix).hexdigest()
        try:
            compile(prefix, tag, 'exec', dont_inherit=True)
        except IndentationError:
            incomplete.append(tag)
        else:
            sources[tag] = prefix
    if not args.observe_only:
        sources.update(CONTROLS)
    spaces, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    actual = {f'{tag}/{mask}':oracle(src,f'{tag}/{mask}',env)
              for tag,src in sources.items() for mask,env in spaces.items()}
    DOC['model'].__globals__['LEAN'] = LEAN
    rows = DOC['model'](sources)
    assert rows.keys() == actual.keys()
    args.output.write_text(json.dumps(dict(rows=rows,cpython=actual,prefixes=prefixes,incomplete=incomplete),indent=2)+'\n')
    if not args.observe_only:
        for label,row in rows.items():
            tag = label.split('/')[0]
            if tag.startswith('pin:') and int(tag[4:]) >= 9:
                assert 'compiler' in row, (label,row)
                continue
            verify(label,row,actual[label])
    print(f'{len(prefixes)} physical prefixes ({len(incomplete)} incomplete); {len(rows)} focused rows including controls')


if __name__ == '__main__':
    main()
