#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare bounded class field stores against unchanged physical prefixes."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-linked-descriptor.py')))
DOC = BASE['DOC']
PIN = 'original/k-python/programs/testsetattr1.py'
DIGEST = '6678be75b36d80340f66e23dacfae4b1af280427bce9bca40558c2cdcc10adba'
NAMES = ('A', 'B', 'saved')
LEAN = BASE['LEAN'].replace('| .scalar (.int n) => toJson n | item',
    '| .scalar (.int n) => toJson n | .scalar (.bool b) => toJson b | item').replace(
    'definition.attributes.map fun (name, value)', '(Core.Closure.Class.scalarFields definition).map fun (name, value)').replace(
    '      ("suites", suiteViews reached.heap', '''      ("instanceRead", toJson (reprStr ((Seeded.generatorGlobals reached.residual
        { context with heap := reached.heap } "a").map fun value =>
          Core.Closure.Class.readAttribute reached.heap value "x"))),
      ("suites", suiteViews reached.heap''')

CONTROLS = {
    'ordered-insert-and-replace': 'class A:\n q = 1\n r = 2\nA.q = 5\nA.t = 6\nassert A.q == 5\n',
    'alias-write': 'class A: pass\nsaved = A\nA.x = 5\nassert saved.x == 5\nsaved.x = 8\nassert A.x == 8\n',
    'distinct-classes-live-instance': 'class A: pass\nclass B: x = 1\na = A()\nA.x = 6\nassert B.x == 1\n',
    'rebind-rhs': 'class A: x = 1\nclass B: x = 2\nsaved = A\nx = 0\ndef c():\n global A, x\n A = B\n x += 1\n'
                  ' return 5\nA.x = c()\nassert A.x == 5\nassert saved.x == 1\n',
    'rhs-fault-before-target': 'class A: pass\nsaved = A\nA = 2\nx = 0\ndef c():\n global x\n x += 1\n'
                               ' assert False\nA.x = c()\n',
    'missing-rhs-before-target': 'class A: pass\nsaved = A\nA = 2\nA.x = missing\n',
    'no-fallback-after-rhs': 'class A: pass\nsaved = A\nA = 2\nx = 0\ndef c():\n global x\n x += 1\n'
                             ' return 5\nA.x = c()\n',
    'name-bool-value': 'class A: pass\nx = True\nA.x = x\nassert A.x == 1\n',
    'unsupported-method-class': 'class A:\n def f(self): return 3\nx = 0\ndef c():\n global x\n x += 1\n'
                                 ' return 5\nA.x = c()\n',
    'reserved-cutoff': 'class A: pass\nA.__name__ = 5\n',
    'mro-cutoff': 'class A: pass\nA.mro = 5\n',
}


def oracle(source, label, recipe, inspect=None, names=NAMES, *, read_inherited=True):
    code = compile(source, label, 'exec', dont_inherit=True)
    env = dict(recipe, __builtins__=dict(recipe['__builtins__']))
    deliveries, callbacks = [], []
    fault = None

    def trace(frame, event, value):
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        if frame.f_code.co_filename == label and frame.f_code.co_name == 'c' and event in ('call', 'return'):
            callbacks.append([event, value])
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as error:
        fault = dict(type=type(error).__name__, name=getattr(error, 'name', None), text=str(error))
    finally:
        sys.settrace(None)
    seen = {}
    classes = {name: dict(identity=seen.setdefault(id(obj), len(seen)), fields=[
        [field, value] for field, value in vars(obj).items()
        if not field.startswith('__') and type(value) in (int, bool)])
        for name in names if type(obj := env.get(name)) is type}
    return dict(classes=classes, counter=env.get('x'), receiver=env.get('A') if type(env.get('A')) is int else None,
                inherited=getattr(env.get('a'), 'x', None) if read_inherited else None,
                callbacks=callbacks, fault=fault, deliveries=deliveries,
                **({} if inspect is None else inspect(env)))


def verify(key, row, actual, label, names=NAMES):
    assert 'compiler' not in row, (key, row)
    ordinary = row['ordinary']
    assert ordinary == row['finite'] and row['globals'] == ordinary['globals'], (key, row)
    completion = DOC['ATTR']['BASE']['completions'](row)
    fault = actual['fault']
    cutoff = label in ('no-fallback-after-rhs', 'unsupported-method-class')
    builder = fault and fault['text'] == '__build_class__ not found'
    if builder:
        assert all('missingBuildClass' in s for s in completion), (key, row)
        assert not row['receipts'] and not ordinary['entries'] and not ordinary['resumes'], (key, row)
        assert not actual['callbacks'], (key, actual)
    elif cutoff:
        assert 'Fault.unsupportedClass' in ordinary['completion'] and row['seeded'].endswith('.unsupported)'), (key, row)
        assert actual['counter'] == 1, (key, actual)
    elif not fault:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    elif fault['type'] == 'NameError':
        assert all(f'nameError "{fault["name"]}"' in s for s in completion), (key, row)
    elif fault['type'] == 'AttributeError':
        payload = r'points :=\s*\[\s*' + r',\s*'.join(map(str, map(ord, fault['text']))) + r'\s*\]'
        assert all('attributeError' in s and re.search(payload, s) for s in completion), (key, row)
    else:
        assert fault['type'] == 'AssertionError' and all('assertionError' in s for s in completion), (key, row)
    identities = {}
    for name in names:
        observed, wanted = row['globals'][name], actual['classes'].get(name)
        if wanted is None:
            assert observed == (actual['receiver'] if name == 'A' else None), (key, row, actual)
            continue
        assert observed['live'] and identities.setdefault(wanted['identity'], observed['class']) == observed['class'], (key, row)
        fields = [] if label == 'unsupported-method-class' else wanted['fields']
        assert observed['fields'] == fields, (key, observed, wanted)
    assert len(identities) == len(set(identities.values())), (key, identities)
    counter = actual['counter']
    if type(counter) is bool:
        counter = f'Silmaril.Languages.Python.Core.Closure.Value.bool {str(counter).lower()}'
    assert row['globals']['x'] == counter, (key, row)
    calls = [n for n, _ in actual['callbacks'] if n == 'call']
    assert ordinary['entries'] == [row['globals']['c']['code'] for _ in calls], (key, row, actual)
    resumes = ordinary['resumes']
    assert len(resumes) == len(calls), (key, row, actual)
    receipts = [(n, result) for n, result in row['receipts'] if n == 'c']
    assert len(receipts) == len(calls), (key, row, actual)
    if calls:
        assert len(calls) == 1 and len(actual['callbacks']) == 2, (key, actual)
        if label in ('rhs-fault-before-target', 'readback-rhs-fault'):
            assert 'Except.error' in receipts[0][1] and resumes[0].endswith('.assertionError'), (key, row)
        else:
            assert 'Except.ok' in receipts[0][1] and resumes == [actual['callbacks'][1][1]], (key, row, actual)
    if label == 'distinct-classes-live-instance' and not builder:
        assert actual['inherited'] == 6 and row['globals']['a']['class'] == row['globals']['A']['class'], (key, row, actual)
        assert 'Except.ok' in row['instanceRead'] and '.int 6' in row['instanceRead'], (key, row)
        assert row['heap'][row['globals']['a']['dict']] == [], (key, row)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    floor = parser.add_mutually_exclusive_group()
    floor.add_argument('--baseline', action='store_true', help='before class field stores')
    floor.add_argument('--store-floor', action='store_true', help='before class field instance readback')
    floor.add_argument('--readback-floor', action='store_true', help='before module instance field stores')
    args = parser.parse_args()
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    lines = raw.splitlines(keepends=True)
    prefixes = {str(n): b''.join(lines[:n]) for n in range(1, len(lines) + 1)}
    sources = {tag: text.decode() for tag, text in prefixes.items()}
    if not args.baseline:
        sources.update(CONTROLS)
    recipes, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    actual = {f'{tag}/{mask}': oracle(text, f'{tag}/{mask}', space)
              for tag, text in sources.items() for mask, space in recipes.items()}
    DOC['model'].__globals__['LEAN'] = LEAN
    rows = DOC['model'](sources)
    args.output.write_text(json.dumps(dict(rows=rows, cpython=actual, prefixes={
        tag: sha256(text).hexdigest() for tag, text in prefixes.items()}), indent=2) + '\n')
    for key, row in rows.items():
        label, mask = key.rsplit('/', 1)
        cutoff, diagnostic = (3, 'statementProfile') if args.baseline else (
            (9, 'expressionProfile') if args.store_floor else (
                (10, 'statementProfile') if args.readback_floor else (len(lines) + 1, '')))
        if label.isdigit() and int(label) >= cutoff:
            assert diagnostic in row['compiler'], (key, row)
        elif label.endswith('-cutoff'):
            assert 'compiler' in row, (key, row)
        else:
            verify(key, row, actual[key], label)
            if label.isdigit() and int(label) >= 5 and mask.startswith('stock'):
                observed = actual[key]
                assert observed['deliveries'] == [5] and observed['fault']['name'] == 'setattr', (key, observed)
                assert observed['classes']['A']['fields'] == [['x', 5]], (key, observed)
                assert row['globals']['a'] is None and not row['receipts'], (key, row)
    print(f'{len(prefixes)} unchanged prefixes; {0 if args.baseline else len(CONTROLS)*len(recipes)} separate controls')


if __name__ == '__main__':
    main()
