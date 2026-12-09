#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Probe checked live field actuals on unchanged prefixes and independent controls."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

ALIAS = runpy.run_path(str(Path(__file__).with_name('check-python-instance-alias-helper.py')))
STOCK, DOC, PINS = ALIAS['STOCK'], ALIAS['DOC'], ALIAS['PINS']
SETUP = 'class A: x = 4\na = A()\nb = a\n'
SHADOW = SETUP.replace('class A: x = 4', 'class A:\n x = 4\n y = 4') + 'b.x = 7\n'
CALL = 'x = 0\ndef c(left, right):\n global x\n x += 1\n assert right == 4\n a.x = 19\n return left\n'
CONTROLS = {
    'class-fallback': SETUP + CALL + 'result = c(a.x, b.x)\n',
    'own-shadow': SHADOW + CALL + 'result = c(a.x, b.y)\n',
    'rebound-callee': SHADOW + CALL + '___assertEqual = c\nresult = ___assertEqual(b.x, a.y)\n',
    'class-name-rebound': SETUP + 'A = 2\n' + CALL + 'result = c(a.x, b.x)\n',
    'receiver-rebound': SETUP + 'prior = a\nclass D: x = 12\nother = D()\n'
                        'def rebind():\n global a, A\n a = other\n A = 3\n return 0\n'
                        'a.z = rebind()\n' + CALL + 'result = c(a.x, b.x)\n',
    'missing-callee': SETUP + 'b.x = 7\nmissing(a.absent, absent)\n',
    'rebound-noncallable': SETUP + 'c = 2\nc(a.absent, absent)\n',
    'missing-helper-captured': SETUP + '___assertEqual(a.absent, 4)\n',
    'left-field-first': SETUP + CALL + 'c(a.left_missing, b.right_missing)\n',
    'left-name-first': SETUP + CALL + 'c(missing, b.right_missing)\n',
    'right-field': SETUP + CALL + 'c(a.x, b.right_missing)\n',
    'binding-failure': SETUP + 'def c(left): return 9\nc(a.x, b.x)\n',
    'reached-body-failure': SETUP + CALL.replace('return left', 'assert False') + 'result = c(a.x, b.x)\n',
    'unclassified-descriptor': ('class D:\n def __get__(self, instance, owner):\n  instance.y = 9\n  return 4\n'
                                'class A: x = D()\na = A()\nb = a\n' + CALL + 'result = c(a.x, b.x)\n'),
}
OBJECTS = ('a', 'b', 'd', 'f', 'prior', 'other')
CLASSES = ('A', 'B', 'D', 'F')


def oracle(source, label, recipe):
    code = compile(source, label, 'exec', dont_inherit=True)
    env, calls, deliveries, fault = dict(recipe, __builtins__=dict(recipe['__builtins__'])), [], [], None

    def trace(frame, event, value):
        name = frame.f_code.co_name
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        if name in ('c', '___assertEqual', 'rebind', '__get__'):
            if event == 'call':
                if name == '___assertEqual':
                    left, right = (frame.f_locals[k] for k in ('self', 'other'))
                    args = [left, right] if type(left) is int and type(right) is int else ['alias', left is right]
                elif name == 'c':
                    args = [frame.f_locals[k] for k in ('left', 'right') if k in frame.f_locals]
                elif name == '__get__':
                    args = [frame.f_locals['instance'] is env['a'], frame.f_locals['owner'] is env['A'],
                            frame.f_locals['self'] is vars(env['A'])['x']]
                else:
                    args = []
                calls.append(['enter', name, args])
            elif event == 'return':
                calls.append(['return', name, value])
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as err:
        fault = dict(kind=type(err).__name__, name=getattr(err, 'name', None), text=str(err))
    finally:
        sys.settrace(None)
    objects = {name: env[name] for name in OBJECTS if name in env and hasattr(env[name], '__dict__')}
    return dict(fault=fault, deliveries=deliveries, calls=calls, result=env.get('result'), counter=env.get('x'),
                own={key: list(map(list, vars(obj).items())) for key, obj in objects.items()},
                aliases={key: [name for name, value in objects.items() if obj is value] for key, obj in objects.items()},
                owners={key: [name for name in CLASSES if type(obj) is env.get(name)] for key, obj in objects.items()})


def verify_reached(key, row, actual):
    label, mask = key.rsplit('/', 1)
    assert 'compiler' not in row, (key, row)
    ordinary = row['ordinary']
    assert ordinary == row['finite'] and ordinary['globals'] == row['globals'], (key, row)
    completions = DOC['ATTR']['BASE']['completions'](row)
    expected = actual['fault']
    descriptor = label == 'unclassified-descriptor' and mask.startswith('stock')
    if descriptor:
        assert expected is None and actual['calls'][:2] == [['enter', '__get__', [True, True, True]], ['return', '__get__', 4]], (key, actual)
        assert 'Fault.unsupportedClass' in ordinary['completion'] and row['seeded'].endswith('.unsupported)'), (key, row)
        assert actual['own'] == {'a': [['y', 9], ['x', 19]], 'b': [['y', 9], ['x', 19]]}, (key, actual)
    elif not expected:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    elif expected['kind'] == 'NameError':
        message = f'nameError "{expected["name"]}"' if expected['name'] else 'missingBuildClass'
        assert all(message in completion for completion in completions), (key, row)
    elif expected['kind'] == 'AttributeError':
        for completion in completions:
            points = re.search(r'points := (\[[\d,\s]+\])', completion)
            assert 'attributeError' in completion and points and json.loads(points[1]) == list(map(ord, expected['text'])), (key, row, actual)
    elif label == 'binding-failure':
        assert expected['kind'] == 'TypeError' and all('positionalArity 1 2' in completion for completion in completions), (key, row)
    elif label == 'reached-body-failure':
        assert expected['kind'] == 'AssertionError' and all('assertionError' in completion for completion in completions), (key, row)
    else:
        raise AssertionError((key, actual))
    globals_ = row['globals']
    assert globals_['result'] == (None if descriptor else actual['result']), (key, row, actual)
    if label in CONTROLS:
        assert globals_['x'] == (0 if descriptor else actual['counter']), (key, row, actual)
    for name, fields in actual['own'].items():
        obj = globals_[name]
        assert obj['live'] and (row['heap'][obj['dict']] if obj['dict'] is not None else []) == ([] if descriptor else fields), (key, row)
        assert [other for other in actual['own'] if globals_[other]['instance'] == obj['instance']] == actual['aliases'][name]
        assert [owner for owner in CLASSES if isinstance(globals_.get(owner), dict) and globals_[owner].get('class') == obj['class']] == actual['owners'][name]
    # Construction receipts are separate; each reached outer invocation has
    # exactly its own receipt and never creates an extra synthetic entry.
    receipts = [(name, result) for name, result in row['receipts'] if name not in CLASSES]
    entries = [name for event, name, _ in actual['calls'] if event == 'enter' and name in ('c', 'rebind')]
    returns = [value for event, name, value in actual['calls'] if event == 'return' and name in ('c', 'rebind')]
    if descriptor:
        entries, returns = [], []
    assert ordinary['entries'] == [globals_[name]['code'] for name in entries], (key, row)
    body_raised = label == 'reached-body-failure' and mask.startswith('stock')
    if body_raised:
        assert returns == [None] and len(ordinary['resumes']) == 1 and 'assertionError' in ordinary['resumes'][0], (key, row, actual)
    else:
        assert ordinary['resumes'] == returns, (key, row, actual)
    entered_helpers = [name for event, name, _ in actual['calls'] if event == 'enter' and name == '___assertEqual']
    planned = [('___assertEqual' if label == 'rebound-callee' and name == 'c' else name) for name in entries] + entered_helpers
    assert [name for name, _ in receipts] == planned, (key, row, actual)
    if body_raised:
        assert 'Except.error' in receipts[0][1] and 'assertionError' in receipts[0][1], (key, row, actual)
    else:
        assert all('Except.ok' in result for _, result in receipts), (key, row, actual)
    if expected:
        assert actual['deliveries'], (key, actual)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--corpus', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    recipes, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    sources, digests, incomplete = {}, {}, []
    for path, digest in PINS.items():
        raw = (args.corpus / 'tests/python/programs' / path).read_bytes()
        assert sha256(raw).hexdigest() == digest
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines) + 1):
            prefix = b''.join(lines[:n])
            label = f'{path}:{n}'
            digests[label] = sha256(prefix).hexdigest()
            try:
                compile(prefix, label, 'exec', dont_inherit=True)
            except IndentationError:
                incomplete.append(label)
            else:
                sources[label] = prefix.decode()
    sources.update(CONTROLS)
    DOC['model'].__globals__['LEAN'] = STOCK['LEAN'].replace('"c", "saved", "prior"', '"c", "rebind", "saved", "prior", "F"')
    rows = DOC['model'](sources)
    actual = {f'{label}/{mask}': oracle(source, f'{label}/{mask}', recipe)
              for label, source in sources.items() for mask, recipe in recipes.items()}
    args.output.write_text(json.dumps(dict(rows=rows, cpython=actual, prefixes=digests, incomplete=incomplete), indent=2) + '\n')
    assert rows.keys() == actual.keys()
    for key, row in rows.items():
        label = key.rsplit('/', 1)[0]
        if label in CONTROLS:
            verify_reached(key, row, actual[key])
        else:
            path, physical = label.rsplit(':', 1)
            if path.endswith('mutable-alias.py') and int(physical) >= 7:
                verify_reached(key, row, actual[key])
            elif path.endswith('test-aliasing.py') and int(physical) >= 14:
                if int(physical) <= 17:
                    verify_reached(key, row, actual[key])
                else:
                    assert 'statementProfile' in row['compiler'], (key, row)
    print(f'{len(digests)} physical prefixes ({len(incomplete)} incomplete), {len(CONTROLS)*len(recipes)} independent controls')


if __name__ == '__main__':
    main()
