#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay independent positional and keyword collectors on the exact kwarg.py pin."""

import argparse
import hashlib
from pathlib import Path
import re
import runpy
import sys

SPREAD = runpy.run_path(str(Path(__file__).with_name('check-python-keyword-spreads.py')))
FIXED = SPREAD['FIXED']
ORACLE, PARITY = SPREAD['ORACLE'], SPREAD['PARITY']


def tail_values(items):
    return tuple(int(re.search(r'\.Value\.int \(?(-?\d+)', item)[1]) for item in items)


def check_result(row, name, oracle):
    a, tail, kwargs = oracle
    value = row['globals'][name]
    head, nested, dictionary = value['values']
    assert head == a and row['heap'][value['tuple']] == value, (name, value)
    assert tail_values(nested['flat']) == tail, (name, nested)
    if tail:
        assert nested['address'] < dictionary['dict'] < value['tuple'], value
        assert row['heap'][nested['address']] == {'flat': nested['flat']}, value
    else:
        assert nested == {'flat': []}, value
    assert row['heap'][dictionary['dict']] == [list(item) for item in kwargs.items()], value
    return nested, dictionary


def controls():
    def helper(left, right):
        if left != right:
            raise AssertionError((left, right))

    space = {'__builtins__': {'___assertEqual': helper}}
    definition = 'def h(a,*tail,**extra):\n    return (a,tail,extra)\n'
    cases = [
        ('named_fixed', definition + 'result=h(a=9,extra=2,tail=1)\n', (9, (), {'extra':2,'tail':1})),
        ('alias_order', definition + 'alias=h\nd={"z":7,"a2":1}\ne=d\nd["a2"]=8\n'
         'result=alias(1,9,2,**e,x=4,**{"y":3})\n'
         'tailref=result[1]\ndictref=result[2]\n___assertEqual(result[1],(9,2))\n',
         (1, (9,2), {'z':7,'a2':8,'x':4,'y':3})),
        ('independent_empty', definition + 'old=h(1)\nresult=h(1)\n', (1, (), {})),
        ('optional_fixed', definition.replace('h(a,', 'h(a=7,') + 'result=h(**{"z":3})\n', (7, (), {'z':3})),
        ('missing', definition + 'result=h(**{"unknown":7})\n', [[['unknown',7]]]),
        ('binding_duplicate', definition + 'result=h(1,2,3,**{"a":7},**{})\n', [[['a',7]], []]),
        ('merge_duplicate', definition + 'result=h(1,2,a=9,**{"a":7},**absent)\n', [[['a',7]]]),
        ('read_before_binding', definition + 'result=h(1,2,a=9,**absent)\n', []),
        ('positionals_first', definition + 'result=h(1,missing,**{absent:7})\n', []),
        ('delayed_nonstring', definition + 'result=h(1,2,**{3:7},**{"z":9})\n', [[[3,7]], [['z',9]]]),
        ('nonmapping_first', definition + 'result=h(1,2,**0,**absent)\n', []),
        ('tuple_mismatch', definition + 'result=h(1)\n___assertEqual(result[1],(4,))\n', (1, (), {})),
        ('index_before_rhs', definition + 'result=h(1,2)\n___assertEqual(result[8],(4,))\n', (1, (2,), {})),
        ('noncallable_after_rhs', definition + 'result=h(1,2)\n___assertEqual=0\n___assertEqual(result[1],(4,))\n',
         (1, (2,), {})),
    ]
    rows = FIXED['rows_for']((label, 'supplied', source) for label, source, _ in cases)
    messages = {
        'missing': "h() missing 1 required positional argument: 'a'",
        'binding_duplicate': "h() got multiple values for argument 'a'",
        'merge_duplicate': "h() got multiple values for keyword argument 'a'",
        'delayed_nonstring': 'keywords must be strings',
        'nonmapping_first': 'h() argument after ** must be a mapping, not int',
    }
    for label, source, expected in cases:
        row = rows[label]
        env, fault, _, entries, helpers = ORACLE(source, space, helper)
        if isinstance(expected, tuple):
            assert env['result'] == expected and list(env['result'][2]) == list(expected[2]), label
            assert env['result'][1] is entries[-1]['tail'] and env['result'][2] is entries[-1]['extra'], label
            nested, dictionary = check_result(row, 'result', env['result'])
            if label == 'independent_empty':
                old_tail, old_kw = check_result(row, 'old', env['old'])
                assert old_tail == nested == {'flat': []} and env['old'][1] is env['result'][1]
                assert old_kw != dictionary and env['old'][2] is not env['result'][2]
                assert len(row['heap']) == 4
                PARITY(row, [0,0], ['h','h'])
            elif label == 'alias_order':
                assert env['d'] is env['e'] and env['dictref'] is env['result'][2] is entries[-1]['extra']
                assert env['tailref'] is env['result'][1] and row['globals']['tailref'] == nested
                assert row['globals']['dictref'] == dictionary != row['globals']['d'] == row['globals']['e']
                PARITY(row, [0], ['alias','___assertEqual'])
            elif label == 'tuple_mismatch':
                assert type(fault) is AssertionError and fault.args == (((), (4,)),) and len(helpers) == 1
                PARITY(row, [0], ['h','___assertEqual'], 'assertionTuplePair')
                assert len(row['heap']) == 3
            elif label == 'index_before_rhs':
                assert type(fault) is IndexError and not helpers and len(row['heap']) == 3
                PARITY(row, [0], ['h'], 'ExceptionClass.indexError')
            elif label == 'noncallable_after_rhs':
                assert type(fault) is TypeError and not helpers and len(row['heap']) == 4
                PARITY(row, [0], ['h'], 'ExceptionClass.typeError')
                FIXED['match_type_error'](row, fault)
            else:
                assert fault is None and not helpers
                PARITY(row, [0], ['h'])
        else:
            assert not entries and not helpers and 'result' not in env, label
            if label in messages:
                assert type(fault) is TypeError and str(fault) == messages[label], (label, fault)
                PARITY(row, [], [], 'ExceptionClass.typeError')
                FIXED['match_type_error'](row, fault)
            else:
                name = 'absent' if label == 'read_before_binding' else 'missing'
                assert type(fault) is NameError and fault.name == name, (label, fault)
                PARITY(row, [], [], f'nameError "{name}"')
            assert row['heap'] == expected and row['globals']['result'] is None, (label, row)
    print(f'{len(rows)} separate dual-collector controls passed')


def pinned(corpus):
    path, digest = FIXED['PIN']
    raw = (corpus / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest
    physical = raw.splitlines(keepends=True)
    assert len(physical) == 40
    masks, helper = FIXED['namespaces'](corpus)
    cases = []
    for n in range(1, len(physical)+1):
        text = b''.join(physical[:n]).decode()
        try:
            compile(text, path, 'exec', dont_inherit=True)
        except SyntaxError:
            continue
        cases.extend((f'{n}:{mask}', mask, text) for mask in masks)
    rows = FIXED['rows_for'](cases)
    normal = new_normal = faults = new_faults = 0
    for tag, mask, source in cases:
        n = int(tag.split(':')[0])
        row = rows[tag]
        env, fault, _, entries, helpers = ORACLE(source, masks[mask], helper)
        if n >= 2 and mask in ('true_empty','stock_builtin','stock_helpers_builtin'):
            assert type(fault) is NameError and fault.name == '___assertEqual' and not (entries or helpers)
            PARITY(row, [], [], 'nameError "___assertEqual"')
            assert len(row['heap']) == int(mask.startswith('stock')) and row['globals']['g'] is None
            faults += 1
            new_faults += n >= 20
            continue
        assert fault is None
        expected_entries, receipts = [], []
        if n >= 2:
            expected_entries.append(0)
            receipts += ['<lambda>', '___assertEqual']
        for i, line in enumerate((8,13), 1):
            if n >= line:
                expected_entries.append(1)
                receipts += ['f'] + ['___assertEqual'] * min(3,n-line)
                FIXED['tuple_ref'](row, f't{i}', list(env[f't{i}'][:2]),
                                   [list(item) for item in env[f't{i}'][2].items()])
        dictionaries, addresses = set(), set()
        for i, line in enumerate((22,27,32,37), 3):
            if n < line:
                break
            expected_entries.append(2)
            receipts += ['g'] + ['___assertEqual'] * min(3,n-line)
            result = env[f't{i}']
            assert result == (11, (2,3) if i in (3,5) else (), {'b':22,'c':33} if i in (3,4) else {})
            assert result[1] is entries[i]['args'] and result[2] is entries[i]['kwarg']
            nested, dictionary = check_result(row, f't{i}', result)
            assert dictionary['dict'] not in dictionaries and (not addresses or nested.get('address') not in addresses)
            dictionaries.add(dictionary['dict'])
            if 'address' in nested:
                addresses.add(nested['address'])
        PARITY(row, expected_entries, receipts)
        assert len(entries) == len(expected_entries) and len(helpers) == receipts.count('___assertEqual')
        assert row['globals']['g'] == ({'code':2} if n >= 20 else None)
        if n == 40:
            assert len(entries) == 7 and len(helpers) == 19 and len(receipts) == 26
            assert len(dictionaries) == 4 and len(addresses) == 2
            assert len(row['heap']) == 25 + int(mask.startswith('stock'))
            assert all(result.startswith('Except.ok ') for _, result in row['receipts'])
        normal += 1
        new_normal += n >= 20
    assert (len(rows), normal, faults, new_normal, new_faults) == (266,155,111,84,63)
    print('266 actual-mask observations: 147 new admissions (84 normal, 63 delivered NameErrors per runner); '
          'whole-file delta: four normals, three delivered NameErrors')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3,13,5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path)
    args = parser.parse_args()
    controls()
    if args.corpus:
        pinned(args.corpus)
