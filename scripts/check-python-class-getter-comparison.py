#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay class-namespace getter comparisons with the original Python recipes."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

GETTER = runpy.run_path(str(Path(__file__).with_name('check-python-getter-comparison.py')))
DOC, LEAN = GETTER['DOC'], GETTER['LEAN']
PIN = 'original/k-python/programs/testgetattr2.py'
DIGEST = '2ee247579a6fafd5f0a61593ec4336275ae4363929e440be57390bb6fb5a8907'


def program(getter, rhs='return 5', setup='', receiver='B', tail=''):
    def indent(text):
        return ''.join(f'  {line}\n' for line in text.splitlines())
    return ('class A:\n def __get__(self, instance, owner):\n' + indent(getter) +
            'class B: y = A()\nx = 0\n' + setup + 'def c():\n' + indent(rhs) +
            f'assert {receiver}.y == c()\n' + tail)


CHECK = 'assert self.__class__ is A and instance is None and owner is B\n'
COUNT = 'global x\nx += 1\n'
ALIAS = 'saved = B\nclass D: pass\nB = D\n'
CONTROLS = {
    'writes': program(CHECK + COUNT + 'self.z = 8\nglobal seen\nseen = owner\nreturn 5', 'assert x == 1\nreturn 5'),
    'live-alias': program(CHECK.replace('owner is B', 'owner is saved') + 'return 5', setup=ALIAS, receiver='saved'),
    'not-rebound-owner': program(CHECK + 'return 5', setup=ALIAS, receiver='saved'),
    'left-fault': program(CHECK + COUNT + 'self.z = 8\nassert False', 'global x\nx += 2\nreturn 5'),
    'right-fault': program(CHECK + COUNT + 'return 5', 'global x\nx += 2\nassert False'),
    'early-miss': program(CHECK.replace('is A', 'is absent') + 'return 5'),
    'late-miss': program(CHECK.replace('owner is B', 'owner is absent') + 'return 5'),
    'short-circuit': program(CHECK.replace('is A', 'is B').replace('owner is B', 'owner is absent') + 'return 5'),
    'save-before-rhs': program(CHECK + COUNT + 'return 5', 'global B, x\nx += 2\nB = 9\nreturn 5', setup='saved = B\n'),
    'right-value-false': program(CHECK + 'return 7'),
    'unrelated-class-scalar': ('class A:\n def __get__(self, instance, owner): return 5\n'
                               'class B: y = A()\nclass D: y = 5\nassert D.y == 5\n'),
    'instance-is-not-none': program(CHECK + 'return 5', setup='b = B()\n', receiver='b'),
    'instance-path': program(CHECK.replace('instance is None', 'instance.__class__ is B') + 'return 5',
                             setup='b = B()\n', receiver='b'),
    'unclassified-slot': ('class A:\n def __set__(self, instance, value): pass\n'
                          'class D:\n def __get__(self, instance, owner): return 5\n'
                          'class B: y = A()\nx = 0\n'
                          'def c():\n global x\n x += 2\n return 5\nassert B.y == c()\n'),
}


def observe(source, label, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, label, 'exec', dont_inherit=True)
    entries, deliveries, returns, actuals = [], [], [], []

    def trace(frame, event, arg):
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        if frame.f_code.co_filename == label and frame.f_code.co_name in ('__get__', 'c'):
            if event == 'call':
                entries.append(frame.f_code.co_name)
                if entries[-1] == '__get__':
                    args = frame.f_locals
                    owner = env.get('saved', env['B'])
                    field = 'x' if label.startswith('pin:') else 'y'
                    actuals.append(dict(descriptor=args['self'] is vars(owner)[field],
                                        actual_class=type(args['self']) is env['A'],
                                        none=args['instance'] is None,
                                        instance=args['instance'] is not None and args['instance'] is env.get('b'),
                                        owner=args['owner'] is owner,
                                        captured=frame.f_builtins is env['__builtins__']))
            elif event == 'return':
                returns.append(arg)
        return trace

    previous = sys.gettrace()
    fault = None
    try:
        sys.settrace(trace)
        exec(code, env)
    except Exception as exc:
        fault = dict(type=type(exc).__name__, name=getattr(exc, 'name', None),
                     builder=str(exc) == '__build_class__ not found')
    finally:
        sys.settrace(previous)
    owner = env.get('saved', env.get('B'))
    field = 'x' if label.startswith('pin:') else 'y'
    member = vars(owner).get(field) if isinstance(owner, type) else None
    return dict(entries=entries, returns=returns, deliveries=deliveries, fault=fault, actuals=actuals,
                fields=list(map(list, vars(member).items())) if member is not None else None,
                seen=owner is not None and env.get('seen') is owner, x=env.get('x'))


def verify(label, row, cp):
    assert 'compiler' not in row, (label, row)
    ordinary = row['ordinary']
    assert row['finite'] == ordinary and row['globals'] == ordinary['globals'] and row['heap'] == ordinary['heap'], label
    assert row['suites'] == row['ordinarySuites'] == row['finiteSuites'], label
    completions = DOC['ATTR']['BASE']['completions'](row)
    fault = cp['fault']
    boundary = label.startswith('unclassified-slot/') and not (fault and fault['builder'])
    if boundary:
        assert fault['type'] == 'AssertionError' and cp['entries'] == ['c'] and cp['x'] == 2, (label, cp)
        assert 'unsupportedClass' in completions[0] and completions[1].endswith('ModuleFailure.unsupported)'), (label, completions)
    elif fault:
        token = ('missingBuildClass' if fault['builder'] else 'assertionError' if fault['type'] == 'AssertionError'
                 else f'nameError "{fault["name"]}"')
        assert all(token in c for c in completions), (label, fault, completions)
    else:
        assert DOC['ATTR']['BASE']['normal'](row), (label, completions)
    selected = [(name, value) for name, value in row['receipts'] if name in ('__get__', 'c')]
    entries = [] if boundary else cp['entries']
    assert [name for name, _ in selected] == entries, (label, selected, cp)
    assert len(ordinary['entries']) == len(ordinary['resumes']) == len(entries), (label, ordinary)
    assert row['globals']['x'] == (0 if boundary else cp['x']), (label, row['globals'])
    for (_, returned), expected in zip(selected, [] if boundary else cp['returns'], strict=True):
        assert ('Except.error' if expected is None else f'.Value.int {expected})') in returned, (label, returned, expected)
    if '__get__' in entries:
        assert len(cp['actuals']) == 1, (label, cp)
        args = cp['actuals'][0]
        instance = label.startswith(('instance-path/', 'instance-is-not-none/'))
        assert args == dict(descriptor=True, actual_class=True, none=not instance,
                            instance=instance, owner=True, captured=True), (label, args)
        owner = row['suites'].get('saved', row['suites'].get('B'))
        member = dict(owner['fields'])['x' if label.startswith('pin:') else 'y']
        assert member['fields'] == cp['fields'], (label, member, cp)
        assert row['globals']['A']['method'][1][0] == ordinary['entries'][0], (label, ordinary)
        if cp['seen']:
            assert row['suites']['seen']['identity'] == owner['identity'], (label, row)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--observe-only', action='store_true')
    args = parser.parse_args()
    raw = (args.corpus/'tests/python/programs'/PIN).read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    lines = raw.splitlines(keepends=True)
    prefixes, incomplete, sources = {}, [], {}
    for line in range(1, len(lines)+1):
        tag, source = f'pin:{line}', b''.join(lines[:line])
        prefixes[tag] = sha256(source).hexdigest()
        try:
            compile(source, tag, 'exec', dont_inherit=True)
        except IndentationError:
            incomplete.append(tag)
        else:
            sources[tag] = source
    if not args.observe_only:
        sources.update(CONTROLS)
    recipes, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    cp = {f'{tag}/{mask}': observe(source, f'{tag}/{mask}', recipe)
          for tag, source in sources.items() for mask, recipe in recipes.items()}
    DOC['model'].__globals__['LEAN'] = LEAN
    rows = DOC['model'](sources)
    assert rows.keys() == cp.keys()
    args.output.write_text(json.dumps(dict(rows=rows, cpython=cp, prefixes=prefixes, incomplete=incomplete), indent=2)+'\n')
    if not args.observe_only:
        for label, row in rows.items():
            if label.startswith(('pin:8/', 'pin:9/')):
                assert 'expressionProfile' in row['compiler'], (label, row)
                if not cp[label]['fault']['builder']:
                    assert cp[label]['fault']['name'] == 'getattr' and cp[label]['deliveries'] == [8], (label, cp[label])
            else:
                verify(label, row, cp[label])
    print(f'{len(prefixes)} physical prefixes ({len(incomplete)} incomplete); {len(rows)} focused rows; '
          f'CPython prefix fault classes: {dict(Counter((row["fault"] or {}).get("type", "normal") for key, row in cp.items() if key.startswith("pin:")))}')


if __name__ == '__main__':
    main()
