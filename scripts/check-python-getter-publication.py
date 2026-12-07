#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Separate stock getter publication from descriptor dispatch on the pinned prefixes."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

DOC = runpy.run_path(str(Path(__file__).with_name('check-python-literal-docstrings.py')))
PINS = {
    'original/k-python/programs/testsetattr4.py': '5cae159f112a437225969a3169489ba6221e5daea2043db9cbba84018b0268bd',
    'modified/k-python/testsetattr4.py': '305484266b75b755030b13e0993f991cd25ee0540c7d092941ea049aaebb7b3a',
    'original/k-python/programs/testsetattr6.py': '8526491c43d317a8216e5c50bcf37ef8d779041a083b7efc56a0ada418be75dd',
}
LEAN = DOC['LEAN'].replace('"<lambda>", "x",', '"A", "B", "<lambda>", "x",').replace(
    '  | .linkedClass cls => Json.mkObj [("class", toJson cls.identity.address), ("name", toJson cls.name),\n'
    '      ("live", toJson (heap.liveClassDefinition cls).isSome)]',
    '''  | .linkedClass cls =>
    let live := heap.liveClassDefinition cls
    Json.mkObj [("class", toJson cls.identity.address), ("name", toJson cls.name),
      ("live", toJson live.isSome),
      ("method", toJson (live.bind (·.method) |>.map fun (name, fn) =>
        (name, fn.code.key, fn.captures.toList.length))),
      ("fields", toJson (live.map fun definition => definition.attributes.map fun (name, value) =>
        (name, match value with | .scalar (.int n) => toJson n | item => toJson (reprStr item))))]''')
GETTER = 'class A:\n def __get__(self, obj, owner):\n  global x\n  x += 1\n  assert x > 1\n  return self\n z = 9\n'
CONTROLS = {
    'alias': GETTER + 'saved = A\n',
    'no-eager-call': 'x = 0\n' + GETTER,
    'derived-cutoff': 'class Parent: pass\n' + GETTER.replace('class A:', 'class A(Parent):'),
    'arity-cutoff': 'class A:\n def __get__(self, obj): return self\n',
    'setter-arity-cutoff': 'class A:\n def __set__(self, obj): pass\n',
    'overwritten-cutoff': GETTER + ' __get__ = 0\n',
    'unchecked-body-cutoff': 'class A:\n def __get__(self, obj, owner):\n  assert self is obj, (self, obj)\n',
    'plain-true': 'x = 1\ndef f():\n global x\n x += 1\n assert x > 1\n return x\nf()\n',
    'plain-false': 'x = 0\ndef f():\n global x\n x += 1\n assert x > 1\nf()\n',
    'plain-missing': 'def f(): assert missing > 1\nf()\n',
    'plain-noninteger': 'x = "not an int"\ndef f(): assert x > 1\nf()\n',
}


def oracle(source, label, initial, inspect=None):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, label, 'exec', dont_inherit=True)
    events, fault, deliveries = [], None, []

    def trace(frame, event, value):
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        if frame.f_code.co_filename != label or frame.f_code is code or event not in ('call', 'return'):
            return trace
        name = frame.f_code.co_name
        item = {'event': event, 'name': name, 'counter': env.get('x')}
        if name in ('__get__', '__set__'):
            descriptor = frame.f_locals['self']
            obj = env['b']
            owner = type(obj) if name == '__set__' else env['B']
            item.update(descriptor=descriptor is vars(owner)['y' if name == '__get__' else 'x'],
                        instance=frame.f_locals['instance'] is obj, descriptor_type=type(descriptor) is env['A'],
                        owner=frame.f_locals.get('owner') is owner, supplied=frame.f_locals.get('value'),
                        returns_self=event == 'return' and value is descriptor,
                        y=vars(obj).get('y'), z=vars(descriptor).get('z'))
        if name in ('c', 'f', '__set__') and event == 'return':
            item['value'] = value
        events.append(item)
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as error:
        fault = {'type': type(error).__name__, 'text': str(error), 'name': getattr(error, 'name', None)}
    finally:
        sys.settrace(None)
    obj, owner, cls = (env.get(name) for name in ('b', 'B', 'A'))
    descriptor = next((vars(owner)[f] for f in ('x', 'y') if f in vars(owner)), None) if type(owner) is type else None
    return {**({} if inspect is None else inspect(env)),
            'fault': fault, 'deliveries': deliveries, 'events': events, 'counter': env.get('x'),
            'class': type(cls) is type, 'alias': cls is not None and env.get('saved') is cls,
            'getter': type(cls) is type and '__get__' in vars(cls), 'z': vars(cls).get('z') if type(cls) is type else None,
            'instance_fields': vars(obj) if obj is not None else None,
            'descriptor_fields': vars(descriptor) if descriptor is not None else None}


def verify_run(key, row, actual):
    assert 'compiler' not in row, (key, row)
    ordinary = row['ordinary']
    assert ordinary == row['finite'], (key, row)
    completions = DOC['ATTR']['BASE']['completions'](row)
    fault = actual['fault']
    if not fault:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    elif fault['text'] == '__build_class__ not found':
        assert all('missingBuildClass' in v for v in completions), (key, row)
        assert not actual['events'], (key, actual)
    elif fault['type'] == 'NameError':
        assert all(f'nameError "{fault["name"]}"' in v for v in completions), (key, row)
    elif key.startswith('plain-noninteger/'):
        assert fault['type'] == 'TypeError' and all('unsupported' in v.lower() for v in completions), (key, row)
    else:
        assert fault['type'] == 'AssertionError' and all('assertionError' in v for v in completions), (key, row)
    expected_calls = [e for e in actual['events'] if e['event'] == 'call' and e['name'] not in ('A', 'B')]
    receipts = row['receipts']
    if any(f':{line}/' in key for line in (20, 21, 22, 23)) and not fault:
        assert receipts[0][0] == 'B', (key, row)
        receipts = receipts[1:]
    assert len(expected_calls) == len(ordinary['entries']), (key, row)
    assert row['globals']['x'] == ordinary['globals']['x'], (key, row)
    if key.startswith('plain-noninteger/'):
        assert expected_calls and not ordinary['resumes'] and not row['receipts'], (key, row)
    else:
        assert len(expected_calls) == len(ordinary['resumes']) == len(receipts), (key, row)
        assert row['globals']['x'] == actual['counter'], (key, actual, row)
    assert row['globals']['A'] == ordinary['globals']['A'], (key, row)
    if actual['getter']:
        cls = row['globals']['A']
        assert cls['live'] and cls['method'][0] == '__get__' and cls['method'][1][1] == 0, (key, row)
        assert dict(cls['fields']).get('z') == actual['z'], (key, row)
        if actual['alias']:
            assert row['globals']['saved'] == cls, (key, row)
    else:
        assert row['globals']['A'] is None, (key, row)


def verify_full_oracle(pin, actual, stock):
    calls = [e for e in actual['events'] if e['event'] == 'call']
    if not stock:
        assert actual['fault']['text'] == '__build_class__ not found' and not calls, (pin, actual)
        assert actual['deliveries'] == [3 if pin.startswith('modified/') else 1], (pin, actual)
        return
    assert not actual['fault'], (pin, actual)
    callbacks = [e for e in actual['events'] if e['name'] in ('__get__', '__set__')]
    assert callbacks and all(e['descriptor'] and e['instance'] and e['descriptor_type'] for e in callbacks), actual
    if pin.endswith('testsetattr4.py'):
        assert [e['name'] for e in calls] == ['A', 'B', '__set__'], actual
        assert [e['y'] for e in callbacks] == [None, 6] and all(e['supplied'] == 5 for e in callbacks), actual
        assert actual['instance_fields'] == {'y': 6} and actual['descriptor_fields'] == {}, actual
    else:
        assert [e['name'] for e in calls] == ['A', 'B', 'c', '__get__', '__get__'], actual
        assert [e['counter'] for e in callbacks] == [1, 2, 2, 3] and all(e['owner'] for e in callbacks), actual
        assert [e['z'] for e in callbacks] == [None, None, 2, 2], actual
        assert [e['returns_self'] for e in callbacks] == [False, True, False, True], actual
        assert [e['value'] for e in actual['events'] if e['name'] == 'c' and e['event'] == 'return'] == [2], actual
        assert actual['counter'] == 3 and actual['instance_fields'] == {} and actual['descriptor_fields'] == {'z': 2}, actual


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    recipes, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    sources, prefixes, sizes, incomplete = {}, {}, {}, []
    for pin, digest in PINS.items():
        if not args.baseline and not pin.endswith('testsetattr6.py'):
            continue  # Setter prefixes have their own publication checker.
        raw = (args.corpus / 'tests/python/programs' / pin).read_bytes()
        assert sha256(raw).hexdigest() == digest
        lines = raw.splitlines(keepends=True)
        sizes[pin] = len(lines)
        for n in range(1, len(lines) + 1):
            key, prefix = f'{pin}:{n}', b''.join(lines[:n])
            prefixes[key] = sha256(prefix).hexdigest()
            try:
                compile(prefix, key, 'exec', dont_inherit=True)
            except IndentationError:
                incomplete.append(key)
                continue
            sources[key] = prefix.decode()
    if not args.baseline:
        sources.update(CONTROLS)
    expected = {f'{key}/{mask}': oracle(source, f'{key}/{mask}', recipe)
                for key, source in sources.items() for mask, recipe in recipes.items()}
    DOC['model'].__globals__['LEAN'] = LEAN
    rows = DOC['model'](sources)
    if args.output:
        args.output.write_text(json.dumps({'prefixes': prefixes, 'incomplete': incomplete,
                                          'rows': rows, 'cpython': expected}, indent=2) + '\n')
    assert rows.keys() == expected.keys()
    for key, row in rows.items():
        site, mask = key.rsplit('/', 1)
        actual = expected[key]
        if site in CONTROLS:
            if site.endswith('-cutoff'):
                assert 'moduleClassProfile "A"' in row['compiler'], (key, row)
            else:
                verify_run(key, row, actual)
            continue
        pin, n = site.rsplit(':', 1)
        n = int(n)
        if n == sizes[pin]:
            verify_full_oracle(pin, actual, mask.startswith('stock'))
        if pin.endswith('testsetattr6.py') and not args.baseline:
            verify_run(key, row, actual)
        elif pin.startswith('modified/') and n < 4:
            verify_run(key, row, actual)
        else:
            assert 'moduleClassProfile "A"' in row['compiler'], (key, row)
    print(f'{len(prefixes)} physical prefixes, {len(incomplete)} incomplete; '
          f'{0 if args.baseline else len(CONTROLS)*len(recipes)} controls')


if __name__ == '__main__':
    main()
