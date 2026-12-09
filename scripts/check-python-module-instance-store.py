#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential controls for bounded, live module instance-field assignment."""

import argparse
import json
from pathlib import Path
import runpy
import sys

READ = runpy.run_path(str(Path(__file__).with_name('check-python-class-field-instance-readback.py')))
STOCK = READ['STOCK']
DOC = STOCK['DOC']
SETTER = runpy.run_path(str(Path(__file__).with_name('check-python-setter-publication.py')))
NAMES = (*STOCK['NAMES'], 'D')
OBJECTS = ('a', 'b', 'prior', 'other')
FLAT = 'class A: x = 4\na = A()\n'
RHS = 'x = 0\ndef c():\n global x\n x += 1\n'
CONTROLS = {
    'alias-shadow-and-order': 'class A: x = 4\nB = A\na = B()\nother = B()\nA.x = 6\nassert B.x == 6\n'
                              'b = a\nassert b.x == 6\na.x = 7\nb.y = 8\nb.x = 9\n'
                              'assert a.x == 9\nassert b.y == 8\nassert other.x == 6\n',
    'bool-value': FLAT + 'x = True\na.x = x\nassert a.x == 1\n',
    'after-rhs-rebinding': FLAT + 'class D: x = 12\nother = D()\nprior = a\n' + RHS.replace(
        'global x', 'global x, a') + ' a = other\n prior.x = 17\n return 23\na.x = c()\nassert a.x == 23\n',
    'rebound-class-name': FLAT + 'saved = A\nA = 2\na.x = 7\nassert a.x == 7\nassert saved.x == 4\n',
    'rhs-name-error': FLAT + 'a.x = missing\nmarker = 1\n',
    'rhs-fault-retains-effects': FLAT + RHS + ' a.y = 19\n assert False\na.x = c()\nmarker = 1\n',
    'non-instance-after-rhs': FLAT + RHS.replace('global x', 'global x, a') + ' a = 2\n return 7\na.x = c()\n',
    'non-numeric-after-rhs': FLAT + RHS + 'a.x = c()\n',
    'inherited-after-rhs': 'class A: x = 4\nclass D(A): pass\na = D()\n' + RHS + ' return 7\na.x = c()\n',
    'suite-slot-after-rhs': ('class D:\n def __get__(self, instance, owner): return 4\n'
                            'class A: x = D()\na = A()\n' + RHS + ' return 7\na.x = c()\n'),
    'inherited-setter-after-rhs': ('class D:\n def __set__(self, instance, value): instance.y = value\n'
                                  'class B: x = D()\nclass A(B): pass\na = A()\n' + RHS + ' return 7\na.x = c()\n'),
}
# Reuse the established setter oracle (actual descriptor, receiver, writes,
# faults, call entries, resumptions and receipts), not Python-side shims.
DISPATCH = {key: SETTER['DISPATCH'][key] for key in ('rhs-own-shadow', 'setter-fault', 'unsupported-member')}
CUTOFFS = {'non-instance-after-rhs', 'non-numeric-after-rhs', 'inherited-after-rhs',
           'suite-slot-after-rhs'}
CALLS = {'after-rhs-rebinding', 'rhs-fault-retains-effects', *CUTOFFS}
FAULTS = {'rhs-name-error': ('NameError', 'missing'), 'rhs-fault-retains-effects': ('AssertionError', None),
          'non-instance-after-rhs': ('AttributeError', 'x')}


def instances(env):
    actual = {name: env[name] for name in OBJECTS if name in env and hasattr(env[name], '__dict__')}
    return dict(own={name: list(map(list, vars(value).items())) for name, value in actual.items()},
                aliases={name: [other for other, item in actual.items() if item is value]
                         for name, value in actual.items()},
                owners={name: [cls for cls in NAMES if env.get(cls) is type(value)] for name, value in actual.items()},
                bound={key: key in env for key in OBJECTS}, marker=env.get('marker'))


def values_unbound(row, names):
    return all(row['globals'][name] is None for name in names)


def check_plain(key, row, actual):
    label, mask = key.rsplit('/', 1)
    assert 'compiler' not in row, (key, row)
    state = row['ordinary']
    assert state == row['finite'] and row['globals'] == state['globals'], (key, row)
    faults = DOC['ATTR']['BASE']['completions'](row)
    if not mask.startswith('stock'):
        assert actual['fault']['text'] == '__build_class__ not found' and actual['deliveries'] == [1], (key, actual)
        assert all('missingBuildClass' in status for status in faults), (key, row)
        assert not (row['receipts'] or state['entries'] or state['resumes'] or actual['callbacks']), (key, row)
        assert all(row['globals'][name] is None for name in OBJECTS), (key, row)
        return
    fault = actual['fault']
    assert (fault and (fault['type'], fault['name'])) == FAULTS.get(label), (key, actual)
    assert len(actual['deliveries']) == (1 if fault else 0), (key, actual)
    if label == 'inherited-setter-after-rhs':
        # The model refuses the derived class before constructing a receiver;
        # this is not evidence for its store guard. CPython reaches the setter.
        assert 'Fault.unsupportedClass' in state['completion'] and '.directCallFault' in row['seeded'], (key, row)
        assert actual['counter'] == 1 and actual['own'] == {'a': [['y', 7]]}, (key, actual)
        assert values_unbound(row, ('A', 'a', 'c', 'x')) and not (
            row['receipts'] or state['entries'] or state['resumes']), (key, row)
        return
    if label in CUTOFFS:
        assert 'Fault.unsupportedClass' in state['completion'] and row['seeded'].endswith('.unsupported)'), (key, row)
        assert actual['counter'] == 1 and row['globals']['x'] == 1, (key, row, actual)
        expected_own = {
            'non-instance-after-rhs': {}, 'non-numeric-after-rhs': {'a': [['x', None]]},
            'inherited-after-rhs': {'a': [['x', 7]]}, 'suite-slot-after-rhs': {'a': [['x', 7]]},
        }
        assert actual['own'] == expected_own[label], (key, actual)
        if label == 'non-instance-after-rhs':
            assert row['globals']['a'] == 2, (key, row)
            assert fault['text'] == "'int' object has no attribute 'x' and no __dict__ for setting new attributes"
    elif not fault:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    elif fault['type'] == 'NameError':
        assert all('nameError "missing"' in status for status in faults), (key, row)
    else:
        assert all('assertionError' in status for status in faults), (key, row)
    values = row['globals']
    assert values['marker'] == actual['marker'], (key, row)
    class_ids = {}
    for name, observed in actual['classes'].items():
        value = values[name]
        assert value['live'] and value['fields'] == observed['fields'], (key, name, value, observed)
        assert class_ids.setdefault(observed['identity'], value['class']) == value['class'], (key, row)
    assert len(set(class_ids.values())) == len(class_ids), (key, row)
    for name, entries in actual['own'].items():
        value = values[name]
        assert value['live'], (key, row)
        for cls in actual['owners'][name]:
            assert value['class'] == values[cls]['class'], (key, row, actual)
        aliases = [other for other in actual['own'] if values[other]['instance'] == value['instance']]
        assert aliases == actual['aliases'][name], (key, row, actual)
        expected = [] if label in CUTOFFS else entries
        observed = row['heap'][value['dict']] if value['dict'] is not None else []
        assert expected == observed, (key, name, expected, observed)
    invoked = label in CALLS
    assert [kind for kind, _ in actual['callbacks']] == (['call', 'return'] if invoked else []), (key, actual)
    assert state['entries'] == ([values['c']['code']] if invoked else []), (key, row)
    receipts = [result for name, result in row['receipts'] if name == 'c']
    assert len(receipts) == len(state['resumes']) == int(invoked), (key, row)
    if invoked:
        if label == 'rhs-fault-retains-effects':
            assert 'Except.error' in receipts[0] and state['resumes'][0].endswith('.assertionError'), (key, row)
        elif actual['callbacks'][1][1] is not None:
            assert 'Except.ok' in receipts[0] and state['resumes'] == [actual['callbacks'][1][1]], (key, row)
        else:
            assert 'Except.ok' in receipts[0] and '.none' in state['resumes'][0], (key, row)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--corpus', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    recipes, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    def keys(sources):
        return ((tag, mask, source, recipe) for tag, source in sources.items() for mask, recipe in recipes.items())
    actual = {f'{tag}/{mask}': STOCK['oracle'](src, f'{tag}/{mask}', recipe, instances, NAMES, read_inherited=False)
              for tag, mask, src, recipe in keys(CONTROLS)}
    model = DOC['model']
    model.__globals__['LEAN'] = STOCK['LEAN'].replace('"c", "saved", "prior"', '"c", "marker", "saved", "prior"')
    rows = model(CONTROLS)
    model.__globals__['LEAN'] = SETTER['LEAN']
    descriptor_rows = model(DISPATCH)
    descriptor_actual = {f'{tag}/{mask}': SETTER['GETTER']['oracle'](src, f'{tag}/{mask}', recipe, SETTER['inspect'])
                         for tag, mask, src, recipe in keys(DISPATCH)}
    args.output.write_text(json.dumps(dict(rows=rows, cpython=actual, descriptors=descriptor_rows,
                                           descriptorCPython=descriptor_actual), indent=2) + '\n')
    assert rows.keys() == actual.keys() and descriptor_rows.keys() == descriptor_actual.keys()
    for key, row in rows.items():
        check_plain(key, row, actual[key])
    for key, row in descriptor_rows.items():
        tag = key.split('/')[0]
        SETTER['check_dispatch'](key, row, descriptor_actual[key], tag)
    print(f'{len(rows)} plain and guarded-refusal controls; {len(descriptor_rows)} data-descriptor controls')


if __name__ == '__main__':
    main()
