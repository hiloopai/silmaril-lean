#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""CPython physical-prefix and live-name pair-call controls."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

STOCK = runpy.run_path(str(Path(__file__).with_name('check-python-stock-class-field-store.py')))
DOC = STOCK['DOC']
PINS = {
    'original/lambda-py/python-reference/scope/mutable-alias.py': 'fd23dbf2e25379a7401732f9a6a80104b1a1528be4348f2b3e593b3fdef9ef22',
    'original/lambda-py/python-reference/types/test-aliasing.py': '1c11efaa4bd758b578a2c05090485571c6fdb9a74a9bc0c2171463e42c740209',
}
BASE = 'class A: pass\na = A()\nb = a\na.x = 11\n'
CALLBACK = 'x = 0\ndef c(left, right):\n global x\n x += 1\n left.y = 17\n return 9\n'
CONTROLS = {
    'same-instance': BASE + '___assertEqual(a, b)\nmarker = 1\n',
    'rebound-helper-name': BASE + CALLBACK + '___assertEqual = c\nresult = ___assertEqual(a, b)\n',
    'distinct-names': ('class A: pass\na = A()\na.x = 11\nclass B: pass\nb = B()\n'
                       '___assertEqual(a, b)\nmarker = 1\n'),
    'bind-error': BASE + 'def c(left): return 9\nc(a, b)\n',
    'method-owner-cutoff': 'class A:\n def __call__(self): return 1\na = A()\nb = a\n___assertEqual(a, b)\n',
    'unsupported-override-cutoff': ('class A:\n def __eq__(self, other): return False\n'
                                    'a = A()\n___assertEqual(a, a)\n'),
    'callee-first': BASE + 'absent(missing, a)\n',
    'left-error': BASE + CALLBACK + 'c(missing, a)\n',
    'right-error': BASE + CALLBACK + 'c(a, missing)\n',
}
OBJECTS = ('a', 'b', 'd', 'f')


def oracle(source, label, recipe):
    code = compile(source, label, 'exec', dont_inherit=True)
    env, events, deliveries, fault = dict(recipe), [], [], None

    def trace(frame, event, arg):
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        name = frame.f_code.co_name
        if event == 'call' and name in ('___assertEqual', 'c'):
            left, right = ('self', 'other') if name == '___assertEqual' else ('left', 'right')
            events.append(['call', name, frame.f_locals[left] is frame.f_locals[right]])
        if event == 'return' and name in ('___assertEqual', 'c'):
            events.append(['return', name, arg])
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as err:
        fault = dict(kind=type(err).__name__, name=getattr(err, 'name', None))
        if type(err) is AssertionError:
            (pair,) = err.args
            assert type(pair) is tuple and len(pair) == 2
            fault['aliased'] = pair[0] is pair[1]
            fault['actuals'] = [pair[i] is env.get(name) for i, name in enumerate(('a', 'b' if 'b' in env else 'a'))]
    finally:
        sys.settrace(None)
    objects = {key: env[key] for key in OBJECTS if key in env and hasattr(env[key], '__dict__')}
    return dict(fault=fault, deliveries=deliveries, events=events, own={key: list(map(list, vars(obj).items()))
                for key, obj in objects.items()}, aliases={key: [name for name, value in objects.items() if obj is value]
                for key, obj in objects.items()}, result=env.get('result'), marker=env.get('marker'), counter=env.get('x'))


def verify(key, row, actual):
    label, mask = key.rsplit('/', 1)
    stock = mask.startswith('stock')
    preamble = stock and mask.endswith('_preamble')
    if label.endswith('-cutoff'):
        assert 'moduleClassProfile "A"' in row['compiler'], (key, row)
        if preamble and label == 'unsupported-override-cutoff':
            assert actual['fault'] == dict(kind='AssertionError', name=None, aliased=True, actuals=[True, True]), (key, actual)
        return
    if label.startswith('original/'):
        pin, n = label.rsplit(':', 1)
        cutoff = 7 if pin.endswith('mutable-alias.py') else 14
        if int(n) >= cutoff:
            assert 'expressionProfile' in row['compiler'], (key, row)
            return
    state = row['ordinary']
    assert state == row['finite'] and state['globals'] == row['globals'], (key, row)
    # These calls are unrelated earlier prefixes; their historical Seeded
    # lookup behavior gets checked byte-for-byte by the exact replay.
    if label.startswith('original/') and not label.endswith('mutable-alias.py:6'):
        return
    values = row['globals']
    fault = actual['fault']
    completions = DOC['ATTR']['BASE']['completions'](row)
    bounded = preamble and label == 'distinct-names'
    if bounded:
        assert 'Fault.unsupportedEqualityOperands' in state['completion'], (key, row)
        assert 'Fault.unsupportedEqualityOperands' in row['seeded'], (key, row)
        assert fault == dict(kind='AssertionError', name=None, aliased=False, actuals=[True, True]), (key, actual)
    elif not fault:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    elif fault['kind'] == 'NameError':
        payload = f'nameError "{fault["name"]}"' if fault['name'] is not None else 'missingBuildClass'
        assert all(payload in completion for completion in completions), (key, row, actual)
    elif label == 'bind-error':
        assert fault['kind'] == 'TypeError' and all('positionalArity 1 2' in c for c in completions), (key, row, actual)
    else:
        raise AssertionError((key, actual))
    assert values['result'] == actual['result'] and values['marker'] == actual['marker'], (key, row, actual)
    if label == 'rebound-helper-name':
        assert values['x'] == actual['counter'], (key, row, actual)
    for name, fields in actual['own'].items():
        obj = values[name]
        assert obj['live'] and (row['heap'][obj['dict']] if obj['dict'] is not None else []) == fields, (key, row)
        assert [other for other in actual['own'] if values[other]['instance'] == obj['instance']] == actual['aliases'][name]
    native = [name for _, name, _ in actual['events'] if name == '___assertEqual']
    entered = [name for event, name, _ in actual['events'] if event == 'call' and name == 'c']
    assert state['entries'] == [values['c']['code'] for _ in entered], (key, row)
    assert state['resumes'] == [value for event, name, value in actual['events'] if event == 'return' and name == 'c'], (key, row)
    receipts = [(name, result) for name, result in row['receipts'] if name not in ('A', 'B', 'F')]
    if fault and not bounded:
        assert actual['deliveries'] and not receipts and not native and not entered, (key, row, actual)
    elif bounded:
        assert not receipts and len(native) == 2, (key, row, actual)
    else:
        assert len(receipts) == 1 and 'Except.ok' in receipts[0][1], (key, row)
        assert receipts[0][0] == '___assertEqual', (key, row)
        assert len(native) == (0 if entered else 2) and all(same is True for event, _, same in actual['events'] if event == 'call'), (key, actual)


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
    DOC['model'].__globals__['LEAN'] = STOCK['LEAN'].replace('"c", "saved", "prior"', '"c", "marker", "saved", "prior"')
    rows = DOC['model'](sources)
    actual = {f'{label}/{mask}': oracle(source, f'{label}/{mask}', recipe)
              for label, source in sources.items() for mask, recipe in recipes.items()}
    args.output.write_text(json.dumps(dict(rows=rows, cpython=actual, prefixes=digests, incomplete=incomplete), indent=2) + '\n')
    assert rows.keys() == actual.keys()
    for key, row in rows.items():
        verify(key, row, actual[key])
    print(f'{len(digests)} physical prefixes ({len(incomplete)} incomplete), {len(CONTROLS)*len(recipes)} independent controls')


if __name__ == '__main__':
    main()
