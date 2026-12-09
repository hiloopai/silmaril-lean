#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Probe direct live class writes and field actuals through real aliases."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

ATTR = runpy.run_path(str(Path(__file__).with_name('check-python-attribute-actual.py')))
STOCK, DOC = ATTR['STOCK'], ATTR['DOC']
PIN, SHA = next((name, digest) for name, digest in ATTR['PINS'].items() if name.endswith('/test-aliasing.py'))
SETUP = 'class A: x = 4\na = A()\nb = a\nB = A\nb.x = 7\n'
TAKE = 'def f(left, right):\n assert right == 2\n return left\n'
CONTROLS = {
    'class-shadow': SETUP + 'A.x = 2\n' + TAKE + 'result = f(a.x, B.x)\n',
    'callee-rebound': SETUP + 'B.x = 2\n' + TAKE + '___assertEqual = f\nresult = ___assertEqual(B.x, A.x)\n',
    'rhs-rebind': SETUP + 'class D: x = 12\ndef c():\n global A\n A = D\n a.y = 8\n return 2\nA.x = c()\n'
                  + TAKE + 'result = f(B.x, A.x)\n',
    'rhs-fault': SETUP + 'def c():\n a.y = 8\n assert False\nA.x = c()\n',
    'rhs-unknown-owner': SETUP + 'def c():\n global A\n A = 3\n a.y = 8\n return 2\nA.x = c()\n',
    'missing-callee': SETUP + 'A.x = 2\nmissing(B.absent, absent)\n',
    'class-first-argument-fault': SETUP + 'A.x = 2\n' + TAKE + 'f(B.absent, missing)\n',
    'class-second-argument-fault': SETUP + 'A.x = 2\n' + TAKE + 'f(B.x, A.absent)\n',
    'binder-fault': SETUP + 'A.x = 2\ndef f(left): return left\nf(B.x, a.x)\n',
    'suite-descriptor': ('class D:\n def __get__(self, instance, owner): return 2\n'
                         'class A: x = D()\nB = A\n' + TAKE + 'result = f(B.x, 2)\n'),
    'custom-metaclass': ('class C: pass\nclass D(C.__class__):\n def __setattr__(self, name, value):\n'
                         '  C.__class__.__setattr__(self, "y", value)\n'
                         'class A(metaclass=D): x = 4\nB = A\nA.x = 2\n'),
}
CLASSES = ('A', 'B', 'D')
INSTANCES = ('a', 'b')


def oracle(source, label, recipe):
    code = compile(source, label, 'exec', dont_inherit=True)
    env = dict(recipe, __builtins__=dict(recipe['__builtins__']))
    calls, delivered, fault = [], [], None

    def trace(frame, event, value):
        if frame.f_code is code and event == 'exception':
            delivered.append(frame.f_lineno)
        name, locals_ = frame.f_code.co_name, frame.f_locals
        if event == 'call' and name in ('___assertEqual', 'c', 'f', '__get__', '__setattr__'):
            if name == '___assertEqual':
                args = [locals_['self'], locals_['other']]
            elif name == 'f':
                args = [locals_[k] for k in ('left', 'right') if k in locals_]
            elif name == '__get__':
                args = [locals_['instance'] is None, locals_['owner'] is env['B'], locals_['self'] is vars(env['B'])['x']]
            elif name == '__setattr__':
                args = [locals_['self'] is env['B'], locals_['name'], locals_['value']]
            else:
                args = []
            calls.append(['enter', name, args])
        if event == 'return' and name in ('___assertEqual', 'c', 'f', '__get__', '__setattr__'):
            calls.append(['return', name, value])
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as error:
        fault = dict(kind=type(error).__name__, name=getattr(error, 'name', None), text=str(error))
    finally:
        sys.settrace(None)
    classes = {k: env[k] for k in CLASSES if isinstance(env.get(k), type)}
    objects = {k: env[k] for k in INSTANCES if k in env}
    fields = {k: [[key, value] for key, value in vars(cls).items() if not key.startswith('__') and type(value) is int]
              for k, cls in classes.items()}
    return dict(fault=fault, deliveries=delivered, calls=calls, result=env.get('result'), fields=fields,
                class_alias={k: [other for other, cls in classes.items() if cls is value] for k, value in classes.items()},
                flat={k: type(value) is type and value.__bases__ == (object,) for k, value in classes.items()},
                own={k: list(map(list, vars(value).items())) for k, value in objects.items()},
                aliases={k: [other for other, obj in objects.items() if obj is value] for k, value in objects.items()},
                owners={k: [other for other, cls in classes.items() if cls is type(value)] for k, value in objects.items()},
                A_scalar=env.get('A') if type(env.get('A')) is int else None)


def verify(key, row, actual):
    label, mask = key.rsplit('/', 1)
    stock = mask.startswith('stock')
    fault = actual['fault']
    if label == 'custom-metaclass':
        assert 'moduleClassProfile' in row['compiler'] or 'statementProfile' in row['compiler'], (key, row)
        if stock:
            assert fault is None and actual['calls'] == [['enter', '__setattr__', [True, 'x', 2]],
                                                        ['return', '__setattr__', None]], (key, actual)
            assert actual['fields']['A'] == [['x', 4], ['y', 2]] and not actual['flat']['A'], (key, actual)
        return
    assert 'compiler' not in row, (key, row)
    state = row['ordinary']
    assert state == row['finite'] and state['globals'] == row['globals'], (key, row)
    completions = DOC['ATTR']['BASE']['completions'](row)
    declined = stock and label in ('suite-descriptor', 'rhs-unknown-owner')
    if declined:
        assert 'Fault.unsupportedClass' in state['completion'] and row['seeded'].endswith('.unsupported)'), (key, row)
        if label == 'suite-descriptor':
            assert fault is None and actual['calls'][:2] == [['enter', '__get__', [True, True, True]],
                                                           ['return', '__get__', 2]], (key, actual)
        else:
            assert fault['kind'] == 'AttributeError' and fault['name'] == 'x', (key, actual)
    elif not fault:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    elif fault['kind'] == 'NameError':
        message = f'nameError "{fault["name"]}"' if fault['name'] else 'missingBuildClass'
        assert all(message in c for c in completions), (key, row)
    elif fault['kind'] == 'AttributeError':
        for completion in completions:
            points = re.search(r'points := (\[[\d,\s]+\])', completion)
            assert 'attributeError' in completion and points and json.loads(points[1]) == list(map(ord, fault['text'])), (key, row, actual)
    elif label == 'rhs-fault':
        assert fault['kind'] == 'AssertionError' and all('assertionError' in c for c in completions), (key, row)
    else:
        assert label == 'binder-fault' and fault['kind'] == 'TypeError' and all('positionalArity 1 2' in c for c in completions), (key, row)
    globals_ = row['globals']
    for name in CLASSES:
        obj = globals_[name]
        if name not in actual['fields']:
            assert obj == (actual['A_scalar'] if name == 'A' else None), (key, row, actual)
            continue
        assert obj['live'] and obj['fields'] == actual['fields'][name], (key, row, actual)
        assert [other for other in actual['fields'] if globals_[other]['class'] == obj['class']] == actual['class_alias'][name], (key, row, actual)
    for name in INSTANCES:
        obj = globals_[name]
        if name not in actual['own']:
            assert obj is None, (key, row, actual)
            continue
        assert obj['live'] and (row['heap'][obj['dict']] if obj['dict'] is not None else []) == actual['own'][name], (key, row, actual)
        assert [other for other in actual['own'] if globals_[other]['instance'] == obj['instance']] == actual['aliases'][name], (key, row, actual)
        assert [other for other in actual['fields'] if globals_[other]['class'] == obj['class']] == actual['owners'][name], (key, row, actual)
    assert globals_['result'] == (None if declined else actual['result']), (key, row, actual)
    calls = [name for event, name, _ in actual['calls'] if event == 'enter']
    returns = [value for event, name, value in actual['calls'] if event == 'return' and name in ('c', 'f')]
    if label == 'suite-descriptor' and stock:
        calls, returns = [], []
    entries = [name for name in calls if name in ('c', 'f')]
    assert state['entries'] == [globals_[name]['code'] for name in entries], (key, row, actual)
    raised = label == 'rhs-fault' and stock
    if raised:
        assert returns == [None] and len(state['resumes']) == 1 and 'assertionError' in state['resumes'][0], (key, row, actual)
    else:
        assert state['resumes'] == returns, (key, row, actual)
    receipts = [(name, result) for name, result in row['receipts'] if name not in CLASSES]
    assert [name for name, _ in receipts] == ['___assertEqual' if name == 'f' and label == 'callee-rebound' else name
                                             for name in calls], (key, row, actual)
    assert all(('Except.error' if raised else 'Except.ok') in result for _, result in receipts), (key, row, actual)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--corpus', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    recipes, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert sha256(raw).hexdigest() == SHA
    prefixes, sources, incomplete = {}, {}, []
    for n in range(1, len(lines := raw.splitlines(keepends=True)) + 1):
        label, prefix = f'{PIN}:{n}', b''.join(lines[:n])
        prefixes[label] = sha256(prefix).hexdigest()
        try:
            compile(prefix, label, 'exec', dont_inherit=True)
        except IndentationError:
            incomplete.append(label)
        else:
            sources[label] = prefix.decode()
    sources.update(CONTROLS)
    DOC['model'].__globals__['LEAN'] = STOCK['LEAN']
    rows = DOC['model'](sources)
    actual = {f'{label}/{mask}': oracle(source, f'{label}/{mask}', recipe)
              for label, source in sources.items() for mask, recipe in recipes.items()}
    args.output.write_text(json.dumps(dict(rows=rows, cpython=actual, prefixes=prefixes, incomplete=incomplete), indent=2) + '\n')
    assert rows.keys() == actual.keys()
    for key, row in rows.items():
        label, mask = key.rsplit('/', 1)
        if label in CONTROLS or label.endswith((':17', ':18', ':19')):
            verify(key, row, actual[key])
        if label.endswith((':18', ':19')):
            previous = rows[f'{PIN}:{17 if label.endswith(":18") else 18}/{mask}']
            if not (mask.startswith('stock') and mask.endswith('_preamble')):
                assert row == previous, (key, row, previous)
                continue
            assert actual[key]['fields'] == {'A': [['x', 2]], 'B': [['x', 2]]}
            assert actual[key]['own'] == {'a': [['x', 1]], 'b': [['x', 1]]}
            for cls in ('A', 'B'):
                assert row['globals'][cls]['class'] == previous['globals'][cls]['class'], (key, row)
            for obj in INSTANCES:
                assert row['globals'][obj] == previous['globals'][obj], (key, row)
            assert len(row['heap']) == len(previous['heap']), (key, row)
            changed = [i for i, (a, b) in enumerate(zip(previous['heap'], row['heap'])) if a != b]
            assert changed == ([row['globals']['A']['class']] if label.endswith(':18') else []), (key, changed)
            receipts = row['receipts']
            assert receipts == (previous['receipts'] if label.endswith(':18') else previous['receipts'] + [receipts[-1]])
            assert row['ordinary']['entries'] == previous['ordinary']['entries'] and row['ordinary']['resumes'] == previous['ordinary']['resumes']
    print(f'{len(prefixes)} physical prefixes ({len(incomplete)} incomplete), {len(CONTROLS)*len(recipes)} independent controls')


if __name__ == '__main__':
    main()
