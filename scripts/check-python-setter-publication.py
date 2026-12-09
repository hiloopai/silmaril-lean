#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check setter publication, assignment, and readback against physical prefixes."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-linked-descriptor.py')))
GETTER = runpy.run_path(str(Path(__file__).with_name('check-python-getter-publication.py')))
DOC = BASE['DOC']
PINS = {name: digest for name, digest in GETTER['PINS'].items() if name.endswith('testsetattr4.py')}

LEAN = BASE['LEAN'].replace('private def observeData', '''private def methods {source : Source.Module}
    (compiled : Compiled source) (heap : Core.Closure.Heap) (get : String → Option Core.Closure.Value) : Json :=
  Json.mkObj (["A", "saved"].filterMap fun name => do
    let .linkedClass cls ← get name | none
    let live ← heap.liveClassDefinition cls
    let (_, fn) ← live.method
    let block ← compiled.linked[fn.code.key]?
    let body ← (Core.Closure.Dispatch.resolve compiled.table fn.code).toOption
    let checkedBody := match body.body with
      | .tryExcept ⟨[.assertConjunction tests (.assertionTuple items)], [], []⟩
          (.mutate (.storeAttribute _ "y" _) (.ret (.literal .none))) =>
        tests.length == 3 && items.length == 3
      | _ => false
    return (name, Json.mkObj [("code", toJson fn.code.key), ("path", toJson block.path),
      ("arity", toJson body.parameters.slots.length), ("captures", toJson fn.captures.toList.length),
      ("body", toJson checkedBody), ("lookup", toJson (decide
        (Core.Closure.Class.lookupMethod heap live "__set__" = .ok (some fn))))]))
private def setterGuards (heap : Core.Closure.Heap) (get : String → Option Core.Closure.Value) : Json :=
  match get "b" with
  | some v@(.linkedInstance _) =>
    let ordinary := match Core.Closure.Class.storeAttribute heap v "x" (.int 5) with
      | .error .unsupportedClass => true
      | _ => false
    let linked := match LinkedDescriptor.select heap v "x" with
      | .error .unsupportedClass => true
      | _ => false
    toJson (ordinary, linked)
  | _ => Json.null
private def observeData''').replace('      ("suites", suiteViews reached.heap', '''      ("methods", methods compiled reached.heap
        (Seeded.generatorGlobals reached.residual { context with heap := reached.heap })),
      ("setterGuards", setterGuards reached.heap
        (Seeded.generatorGlobals reached.residual { context with heap := reached.heap })),
      ("suites", suiteViews reached.heap''')

SETTER = ('class A:\n def __set__(self, instance, value):\n'
          '  assert self.__class__ is A and instance is b and value == 5, (self, instance, value)\n'
          '  instance.y = 6\n')
HOLDER = 'class B: x = A()\nb = B()\n'
RETURN = 'def d(instance): return instance\n'
CONTROLS = {
    'alias': SETTER + 'saved = A\n',
    'distinct-sites': SETTER + 'saved = A\n' + SETTER,
    'no-eager-body': 'x = 0\n' + SETTER.replace('  assert', '  global x\n  x += 1\n  assert'),
    'arity-cutoff': 'class A:\n def __set__(self, instance): pass\n',
    'default-cutoff': 'class A:\n def __set__(self, instance, value=5): pass\n',
    'keyword-only-cutoff': 'class A:\n def __set__(self, instance, *, value): pass\n',
    'derived-cutoff': 'class D: pass\n' + SETTER.replace('class A:', 'class A(D):'),
    'capture-cutoff': 'class A:\n def __set__(self, instance, value): return __class__\n',
    'unchecked-body-cutoff': 'class A:\n def __set__(self, instance, value): assert self is instance, (self, value)\n',
    'real-returned-store': SETTER + HOLDER + RETURN + 'd(b).x = 5\n',
    'own-shadow-store': SETTER + HOLDER + "def d(instance):\n instance.__dict__ = {'x': 7}\n return instance\n"
                        'd(b).x = 5\n',
    'different-field-store': SETTER + HOLDER + RETURN + 'd(b).z = 8\n',
    'linked-nondata-store': SETTER + HOLDER + 'x = 0\ndef c():\n global x\n x += 1\n return 7\n'
                            'b.x.z = c()\n',
}


def setter_program(body, assignment='b.x = 5', setup=''):
    return ('class A:\n def __set__(self, instance, value):\n' +
            ''.join('  ' + line + '\n' for line in body.splitlines()) + HOLDER + setup + assignment + '\n')


DISPATCH = {
    'discard-result': setter_program('instance.y = value\nreturn 19', 'b.x = 5\nmarker = 31'),
    'setter-fault': setter_program('instance.y = value\nassert False'),
    'setter-reached-identity-fault': SETTER + HOLDER + 'b.x = 4\n',
    'read-rhs': SETTER + HOLDER + 'x = 5\nb.x = x\n',
    'rhs-fault': SETTER + HOLDER + 'x = 0\ndef c():\n global x\n x += 1\n assert False\nmissing.x = c()\n',
    'receiver-fault': SETTER + HOLDER + 'x = 0\ndef c():\n global x\n x += 1\n return 5\nmissing.x = c()\n',
    'rhs-own-shadow': SETTER + HOLDER + 'x = 0\ndef c():\n global x\n x += 1\n b.__dict__ = {"x": 7}\n'
                      ' return 5\nb.x = c()\n',
    'different-instance': SETTER + HOLDER + 'prior = b\nother = B()\nx = 0\ndef c():\n global b, x\n'
                          ' b = other\n x += 1\n return 5\nb.x = c()\n',
    'rebound-owner': SETTER + HOLDER + 'saved = B\nx = 0\ndef c():\n global B, x\n B = 9\n x += 1\n'
                     ' return 5\nb.x = c()\n',
    'unsupported-member': SETTER + HOLDER + 'x = 0\ndef c():\n global x\n x += 1\n return 5\nb.z = c()\n',
}


READBACK = {
    'assert-distinct': setter_program('instance.y = 19', 'b.x = 5\nassert b.y == 19\nmarker = 31'),
    'assert-false': setter_program('instance.y = 19', 'b.x = 5\nassert b.y == 5\nmarker = 31'),
    'discard-false': setter_program('instance.y = 19', 'b.x = 5\nb.y == 5\nmarker = 31'),
    'missing-before-rhs': setter_program('instance.y = 19', 'b.x = 5\nb.z == c()',
                                        'x = 0\ndef c():\n global x\n x += 1\n return 19\n'),
    'discard-missing-rhs': setter_program('instance.y = 19', 'b.x = 5\nb.y == missing'),
    'compare-before-mutation': setter_program('instance.y = 19', 'b.x = 5\nassert b.y == c()\nmarker = 31',
                                              'x = 0\ndef c():\n global x\n x += 1\n b.y = 28\n return 19\n'),
    'compare-rhs-fault': setter_program('instance.y = 19', 'b.x = 5\nb.y == c()\nmarker = 31',
                                       'x = 0\ndef c():\n global x\n x += 1\n b.y = 28\n assert False\n'),
    'read-rebound': setter_program('instance.y = 19', 'b.x = 5\nprior = b\nb = B()\nassert b.y == 19'),
    'no-read-after-setter-fault': setter_program('instance.y = 19\nassert False', 'b.x = 5\nb.y == c()',
                                                 'x = 0\ndef c():\n global x\n x += 1\n return 19\n'),
    'bool-int-compare': setter_program('instance.y = True', 'b.x = 5\nx = 1\nassert b.y == x'),
    'unsupported-equality': setter_program('instance.y = 19', 'b.x = 5\nb.y == c()',
                                           'x = 0\ndef c():\n global x\n x += 1\n'),
}

READBACK_FAULTS = {
    'assert-false': ('AssertionError', 'assert b.y == 5'),
    'missing-before-rhs': ('AttributeError', 'b.z == c()'),
    'discard-missing-rhs': ('NameError', 'b.y == missing'),
    'compare-rhs-fault': ('AssertionError', 'b.y == c()'),
    'read-rebound': ('AttributeError', 'assert b.y == 19'),
    'no-read-after-setter-fault': ('AssertionError', 'b.x = 5'),
}


def inspect(env):
    a, saved = env.get('A'), env.get('saved')
    def setter(cls):
        return vars(cls).get('__set__') if type(cls) is type else None
    fn = setter(a)
    b = env.get('b')
    return {'method': None if fn is None else {'arity': fn.__code__.co_argcount,
                                               'captures': list(fn.__code__.co_freevars)},
            'same_method': None if saved is None else setter(saved) is fn,
            'holder_alias': None if b is None else type(b) is env['B'],
            'holder_slot_type': None if type(env.get('B')) is not type else type(vars(env['B'])['x']) is a}


def check_publication(key, row, actual, method_body=True):
    ordinary = row['ordinary']
    assert ordinary == row['finite'], (key, row)
    completions = DOC['ATTR']['BASE']['completions'](row)
    assert row['globals']['A'] == ordinary['globals']['A'], (key, row)
    if actual['fault']:
        assert actual['fault']['text'] == '__build_class__ not found', (key, actual)
        assert all('missingBuildClass' in s for s in completions), (key, row)
        assert not row['methods'] and not row['receipts'] and not ordinary['entries'] and not ordinary['resumes'], (key, row)
        assert all(row['globals'][name] is None for name in ('A', 'B', 'saved', 'b')), (key, row)
        return
    assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    assert not ordinary['entries'] and not ordinary['resumes'], (key, row)
    assert [name for name, _ in row['receipts']] == (['B'] if actual['holder_alias'] else []), (key, row)
    assert not any(e['name'] == '__set__' for e in actual['events']), (key, actual)
    for name, method in row['methods'].items():
        published = row['globals'][name]
        assert published['live'] and published['method'] == ['__set__', [method['code'], 0]], (key, row)
        assert method['lookup'] and method['arity'] == 3 and method['captures'] == 0, (key, row)
    if actual['method'] is not None:
        assert actual['method'] == {'arity': 3, 'captures': []} and 'A' in row['methods'], (key, actual, row)
        assert row['methods']['A']['body'] == method_body, (key, row)
    else:
        assert not row['methods'], (key, row)
    if actual['same_method'] is not None:
        assert (row['methods']['A'] == row['methods']['saved']) == actual['same_method'], (key, row)
        assert (row['globals']['A']['class'] == row['globals']['saved']['class']) == actual['same_method'], (key, row)
    if actual['holder_slot_type']:
        live = row['suites']['B']
        x = dict(live['fields'])['x']
        assert x['class'] == row['globals']['A']['class'] and x['fields'] == [], (key, row)
        assert row['suites'] == row['ordinarySuites'] == row['finiteSuites'], (key, row)
        if actual['holder_alias']:
            b = row['globals']['b']
            assert b['class'] == live['identity'] and b['instance'] != x['identity'], (key, row)
            assert not row['heap'][b['dict']] and row['setterGuards'] == [True, True], (key, row)


def check_guard_control(key, label, row, actual):
    state = row['ordinary']
    assert state == row['finite'] and row['setterGuards'] == [True, True], (key, row)
    assert row['methods']['A']['body'] and actual['fault'] is None, (key, row, actual)
    other = label == 'different-field-store'
    nested = label == 'linked-nondata-store'
    shadow = label == 'own-shadow-store'
    callee = 'c' if nested else 'd'
    g = state['globals']
    b = g['b']
    assert state['entries'] == [g[callee]['code']] and len(state['resumes']) == 1, (key, row)
    receipts = row['receipts']
    assert [name for name, _ in receipts] == ['B', callee] and all('Except.ok' in v for _, v in receipts), (key, row)
    expected = [['z', 8]] if other else [['x', 7]] if shadow else []
    assert state['heap'][b['dict']] == row['heap'][row['globals']['b']['dict']] == expected, (key, row)
    assert dict(row['suites']['B']['fields'])['x']['fields'] == [], (key, row)
    calls = [e for e in actual['events'] if e['event'] == 'call']
    assert [e['name'] for e in calls] == ['A', 'B', callee] + ([] if nested or other else ['__set__']), (key, actual)
    if nested:
        assert g['x'] == row['globals']['x'] == actual['counter'] == 1 and state['resumes'] == [7], (key, row)
        assert actual['descriptor_fields'] == {'z': 7} and actual['instance_fields'] == {}, (key, actual)
    else:
        handle = f'identity := {{ address := {b["instance"]} }}'
        assert handle in state['resumes'][0] and handle in receipts[1][1], (key, row)
        if other:
            assert actual['instance_fields'] == {'z': 8}, (key, actual)
        else:
            assert calls[-1]['descriptor'] and calls[-1]['instance'] and calls[-1]['supplied'] == 5, (key, actual)
            assert actual['instance_fields'] == ({'x': 7, 'y': 6} if shadow else {'y': 6}), (key, actual)
    if other:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    else:
        assert 'Fault.unsupportedClass' in state['completion'] and row['seeded'].endswith('.unsupported)'), (key, row)


def inspect_readback(env):
    prior = env.get('prior')
    return {**inspect(env), 'marker': env.get('marker'),
            'prior_fields': None if prior is None else vars(prior)}


def check_dispatch(key, row, actual, label):
    assert 'compiler' not in row, (key, row)
    ordinary = row['ordinary']
    assert ordinary == row['finite'], (key, row)
    assert row['heap'] == ordinary['heap'] and row['suites'] == row['ordinarySuites'] == row['finiteSuites'], (key, row)
    fault = actual['fault']
    if fault and fault['text'] == '__build_class__ not found':
        check_publication(key, row, actual)
        return
    if label in READBACK:
        expectation = READBACK_FAULTS.get(label)
        if expectation is None:
            assert fault is None and not actual['deliveries'], (key, actual)
        else:
            kind, statement = expectation
            line = 1 + READBACK[label].splitlines().index(statement)
            assert fault['type'] == kind and actual['deliveries'] == [line], (key, actual)
    status = DOC['ATTR']['BASE']['completions'](row)
    if label == 'unsupported-member':
        assert 'Fault.unsupportedClass' in status[0] and row['seeded'].endswith('.unsupported)'), (key, row)
    elif label == 'unsupported-equality':
        assert all('unsupportedEqualityOperands' in s or s.endswith('.unsupported)') for s in status), (key, row)
        assert actual['counter'] == 1, (key, actual)
    elif not fault:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    elif fault['type'] == 'NameError':
        assert all(f'nameError "{fault["name"]}"' in s for s in status), (key, row)
    elif fault['type'] == 'AttributeError':
        payload = r'points :=\s*\[\s*' + r',\s*'.join(map(str, map(ord, fault['text']))) + r'\s*\]'
        assert all('attributeError' in s and re.search(payload, s) for s in status), (key, row)
    elif fault['type'] == 'AssertionError':
        kind = 'assertionObjectTuple' if label == 'setter-reached-identity-fault' else 'assertionError'
        assert all(kind in s for s in status), (key, row)
    else:
        raise AssertionError((key, row, actual))
    global_values = row['globals']
    assert global_values == ordinary['globals'], (key, row)
    assert global_values['x'] == actual['counter'], (key, row, actual)
    b = global_values['b']
    expected_fields = {} if label == 'unsupported-member' else actual['instance_fields']
    assert row['heap'][b['dict']] == [list(item) for item in expected_fields.items()], (key, row, actual)
    owner = row['suites']['saved' if label == 'rebound-owner' else 'B']
    descriptor = dict(owner['fields'])['x']
    assert descriptor['class'] == global_values['A']['class'] and not descriptor['fields'], (key, row)
    assert descriptor['identity'] != b['instance'] and b['class'] == owner['identity'], (key, row)
    if label == 'rebound-owner':
        assert global_values['B'] == 9, (key, row)
    if label == 'discard-result':
        assert global_values['marker'] == 31, (key, row)
    if label in READBACK:
        assert global_values['marker'] == actual['marker'], (key, row)
        if label == 'read-rebound':
            prior = global_values['prior']
            assert prior['instance'] != b['instance'] and prior['class'] == b['class'], (key, row)
            assert actual['prior_fields'] == {'y': 19} and row['heap'][prior['dict']] == [['y', 19]], (key, row)
        if label in ('missing-before-rhs', 'no-read-after-setter-fault'):
            assert actual['counter'] == 0 and [e['name'] for e in actual['events'] if e['event'] == 'call'] == [
                'A', 'B', '__set__'], (key, actual)
        if label in ('compare-before-mutation', 'compare-rhs-fault'):
            assert actual['counter'] == 1 and actual['instance_fields'] == {'y': 28}, (key, actual)
    if label == 'different-instance':
        assert global_values['other'] == b and global_values['prior']['instance'] != b['instance'], (key, row)
        assert not row['heap'][global_values['prior']['dict']], (key, row)
    calls = [e for e in actual['events'] if e['event'] == 'call' and e['name'] in ('c', '__set__')]
    names = [e['name'] for e in calls]
    entries = [global_values['c']['code'] if name == 'c' else row['methods']['A']['code'] for name in names]
    assert ordinary['entries'] == entries, (key, row, actual)
    receipt_order = ['B', 'B'] + names if label == 'different-instance' else ['B'] + names
    if label == 'read-rebound':
        receipt_order += ['B']
    assert [name for name, _ in row['receipts']] == receipt_order, (key, row)
    returned = [e for e in actual['events'] if e['event'] == 'return' and e['name'] in names]
    body_receipts = [event for event in row['receipts'] if event[0] in names]
    for call, result, (_, receipt), resume in zip(
            calls, returned, body_receipts, ordinary['resumes'], strict=True):
        if call['name'] == '__set__':
            assert call['descriptor'] and call['instance'] and call['descriptor_type'], (key, actual)
            assert call['supplied'] == (4 if label == 'setter-reached-identity-fault' else 5), (key, actual)
        failed = (call['name'] == 'c' and label in ('rhs-fault', 'compare-rhs-fault')) or (
            call['name'] == '__set__' and fault and (label not in READBACK or label == 'no-read-after-setter-fault'))
        if failed:
            assert 'Except.error' in receipt, (key, row)
            if label == 'setter-reached-identity-fault':
                for observed in (receipt, resume):
                    assert 'assertionObjectTuple' in observed, (key, row)
                    d = f'identity := {{ address := {descriptor["identity"]} }}'
                    r = f'identity := {{ address := {b["instance"]} }}'
                    assert 0 <= observed.find(d) < observed.find(r) < observed.find('.integer 4'), (key, row)
            else:
                assert resume.endswith('.assertionError'), (key, row)
        else:
            assert 'Except.ok' in receipt, (key, row)
            value = result['value']
            expected = 'Silmaril.Languages.Python.Core.Closure.Value.none' if value is None else value
            assert resume == expected, (key, row, actual)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    floor = parser.add_mutually_exclusive_group()
    floor.add_argument('--baseline', action='store_true', help='before setter publication')
    floor.add_argument('--publication-floor', action='store_true', help='before setter dispatch')
    floor.add_argument('--dispatch-floor', action='store_true', help='before setter readback')
    args = parser.parse_args()
    recipes, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    prefixes, sources, incomplete = {}, {}, []
    for pin, digest in PINS.items():
        raw = (args.corpus / 'tests/python/programs' / pin).read_bytes()
        assert sha256(raw).hexdigest() == digest
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines) + 1):
            label, prefix = f'{pin}:{n}', b''.join(lines[:n])
            prefixes[label] = sha256(prefix).hexdigest()
            try:
                compile(prefix, label, 'exec', dont_inherit=True)
            except IndentationError:
                incomplete.append(label)
            else:
                sources[label] = prefix.decode()
    if not args.baseline:
        sources.update(CONTROLS)
        if not args.publication_floor:
            sources.update(DISPATCH)
            if not args.dispatch_floor:
                sources.update(READBACK)
    DOC['model'].__globals__['LEAN'] = LEAN
    rows = DOC['model'](sources)
    oracle = {f'{name}/{mask}': GETTER['oracle'](src, f'{name}/{mask}', env,
                                               inspect_readback if name in READBACK else inspect)
              for name, src in sources.items() for mask, env in recipes.items()}
    assert rows.keys() == oracle.keys()
    args.output.write_text(json.dumps({'rows': rows, 'cpython': oracle, 'prefixes': prefixes,
                                       'incomplete': incomplete}, indent=2) + '\n')
    for key, row in rows.items():
        label, mask = key.rsplit('/', 1)
        actual = oracle[key]
        if label in DISPATCH or label in READBACK:
            check_dispatch(key, row, actual, label)
            continue
        if label in CONTROLS:
            if label.endswith('-cutoff'):
                assert 'moduleClassProfile "A"' in row['compiler'], (key, row)
            elif label in ('alias', 'distinct-sites', 'no-eager-body') or not mask.startswith('stock'):
                check_publication(key, row, actual, label != 'no-eager-body')
                assert row['globals']['x'] == actual['counter'], (key, row)
            else:
                check_guard_control(key, label, row, actual)
            continue
        pin, n = label.rsplit(':', 1)
        first, store = (4, 10) if pin.startswith('modified/') else (2, 8)
        if int(n) >= store:
            GETTER['verify_full_oracle'](pin, actual, mask.startswith('stock'))
        if args.baseline and int(n) >= first:
            assert 'moduleClassProfile "A"' in row['compiler'], (key, row)
        elif args.publication_floor and int(n) >= store:
            assert 'statementProfile' in row['compiler'], (key, row)
        elif int(n) == store or (int(n) > store and not args.dispatch_floor):
            check_dispatch(key, row, actual, 'pinned-prefix')
        elif int(n) > store:
            cutoff = 'expressionProfile' if pin.startswith('modified/') else 'statementProfile'
            assert cutoff in row['compiler'], (key, row)
        else:
            check_publication(key, row, actual)
            if int(n) >= first:
                if mask.startswith('stock'):
                    assert row['methods']['A']['path'] == [0, 0], (key, row)
                else:
                    assert actual['deliveries'] == [first - 1], (key, actual)
    print(f'{len(prefixes)} physical prefixes, {len(incomplete)} incomplete; '
          f'{sum(not label.startswith(("original/", "modified/")) for label in sources) * len(recipes)} controls')


if __name__ == '__main__':
    main()
