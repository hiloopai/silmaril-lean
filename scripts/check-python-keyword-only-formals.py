#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Audit the bounded named-star keyword-only profile, separately from ** formals."""
import argparse
from pathlib import Path
import hashlib
import re
import runpy
import sys

FIXED = runpy.run_path(str(Path(__file__).with_name('check-python-fixed-keyword-collector.py')))
ORACLE = FIXED['DIRECT']['oracle']
PARITY = FIXED['DIRECT']['COLLECTOR']['parity']
DIGEST = 'c36b577d82e5ed326e31660938c7f5e72ce7ef2e727565541938bc10ffcb517d'


def integers(items):
    return [int(re.search(r'\.Value\.int \(?(-?\d+)', item)[1]) for item in items]


def check_tuple(row, outer, actual):
    tail, *keys = actual
    assert row['heap'][outer['address']]['flat'] == outer['flat'], outer
    child, *bound = outer['nested']
    assert child['tail'] == list(tail) and bound == keys, (outer, actual)
    if tail:
        address = child['address']
        assert address < outer['address'] and integers(row['heap'][address]['flat']) == list(tail), outer
    else:
        assert child['address'] is None
    return child['address']


def controls():
    def helper(left, right):
        if left != right:
            raise AssertionError((left, right))

    space = {'__builtins__': {'___assertEqual': helper}}
    definition = 'def h(*tail,a,b=2):\n    return (tail,a,b)\n'
    cases = [
        ('overflow', 'supplied', definition + 'result=h(9,4,1,b=8,a=7)\n', ((9,4,1),7,8)),
        ('optional_before_required', 'supplied', 'def h(*tail,b=-2,a):\n    return (tail,b,a)\n'
         'result=h(a=7)\n', ((),-2,7)),
        ('def_alias', 'supplied', definition + 'alias=h\n' + definition.replace('b=2','b=8')
         + 'old=alias(a=3)\nresult=h(7,a=3)\n', ((7,),3,8)),
        ('spread_order', 'supplied', definition + 'd={"b":6,"a":3}\ne=d\nd["b"]=7\n'
         'result=h(9,5,**e)\n', ((9,5),3,7)),
        ('positional_does_not_bind', 'supplied', definition + 'result=h(1,2,3)\n', []),
        ('multiple_missing', 'supplied', definition.replace('b=2','b') + 'result=h(1)\n', []),
        ('unexpected_before_missing', 'supplied', definition + 'result=h(1,tail=5)\n', []),
        ('duplicate_at_merge', 'supplied', definition + 'result=h(1,a=2,**{"a":3},**absent)\n', [[['a',3]]]),
        ('read_before_binding', 'supplied', definition + 'result=h(1,z=2,b=absent)\n', []),
        ('positional_read_first', 'supplied', definition + 'result=h(absent,a=other)\n', []),
        ('outer_missing_first', 'true_empty', definition + '___assertEqual(h(absent,z=5), ((),1,2))\n', []),
        ('inner_bind_before_helper_type', 'supplied', definition + '___assertEqual=0\n'
         '___assertEqual(h(1,b=2),((1,),2,2))\n', []),
        ('outer_noncallable_late', 'supplied', definition + '___assertEqual=0\n'
         '___assertEqual(h(1,a=2),((1,),2,2))\n', None),
        ('outer_mismatch', 'supplied', definition + '___assertEqual(h(a=7),((),5,2))\n', None),
        ('bare_star_refuses', 'supplied', definition.replace('*tail,','*,').replace('tail,a,b','a,b'), None),
        ('bare_star_mapping_refuses', 'supplied', 'def h(*,a,b=2,**kw):\n    return (a,b,kw)\n', None),
        ('fixed_prefix_refuses', 'supplied', definition.replace('(*tail,','(x,*tail,').replace('(tail,','(x,tail,'), None),
        ('nonliteral_default_refuses', 'supplied', 'd=7\n' + definition.replace('b=2','b=d'), None),
    ]
    rows = FIXED['rows_for']((label, mask, text) for label, mask, text, _ in cases)
    missing = "h() missing 1 required keyword-only argument: 'a'"
    messages = {
        'positional_does_not_bind': missing, 'inner_bind_before_helper_type': missing,
        'multiple_missing': "h() missing 2 required keyword-only arguments: 'a' and 'b'",
        'unexpected_before_missing': "h() got an unexpected keyword argument 'tail'",
        'duplicate_at_merge': "h() got multiple values for keyword argument 'a'",
        'outer_noncallable_late': "'int' object is not callable",
    }
    for label, mask, source, expected in cases:
        env, error, _, entries, helpers = ORACLE(source, space if mask == 'supplied' else {'__builtins__': {}}, helper)
        row = rows[label]
        if label.endswith('refuses'):
            assert error is None and 'compiler' in row, (label,row)
            continue
        if isinstance(expected, tuple):
            assert error is None and env['result'] == expected and env['result'][0] is entries[-1]['tail']
            check_tuple(row, row['globals']['result'], expected)
            if label == 'def_alias':
                assert env['old'] == ((),3,2) and env['old'][0] is entries[0]['tail']
                check_tuple(row, row['globals']['old'], env['old'])
                PARITY(row, [0,1], ['alias','h'])
                assert len(row['heap']) == 3
            else:
                PARITY(row, [0], ['h'])
                assert len(row['heap']) == 1 + bool(expected[0]) + (label == 'spread_order')
            if label == 'spread_order':
                assert env['e'] is env['d'] and row['globals']['d'] == row['globals']['e']
                assert row['heap'][row['globals']['d']['dict']] == [['b',7],['a',3]]
        elif label == 'outer_mismatch':
            assert type(error) is AssertionError and error.args == ((((),7,2),((),5,2)),)
            PARITY(row, [0], ['h','___assertEqual'], 'assertionTuplePair')
            assert len(row['heap']) == 1 and len(entries) == len(helpers) == 1
        else:
            if label == 'outer_noncallable_late':
                assert len(row['heap']) == 2 and len(entries) == 1 and not helpers
                entry_keys, receipts = [0], ['h']
            else:
                assert row['heap'] == expected and not entries and not helpers and 'result' not in env, (label,row)
                entry_keys, receipts = [], []
            if label in messages:
                assert type(error) is TypeError and str(error) == messages[label], (label,error)
                PARITY(row, entry_keys, receipts, 'ExceptionClass.typeError')
                FIXED['match_type_error'](row, error)
            else:
                name = '___assertEqual' if label == 'outer_missing_first' else 'absent'
                assert type(error) is NameError and error.name == name, (label,error)
                PARITY(row, entry_keys, receipts, f'nameError "{name}"')
    print(f'{len(rows)} separate keyword-only formal controls passed')


def pinned(corpus):
    path = FIXED['PIN'][0].replace('kwarg.py','kwonlyargs.py')
    raw = (corpus / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    physical = raw.splitlines(keepends=True)
    spaces, helper = FIXED['namespaces'](corpus)
    cases = []
    # The trailing mapping-collector regression owns the later prefixes.
    for n in range(1, 9):
        text = b''.join(physical[:n]).decode()
        try:
            compile(text, path, 'exec', dont_inherit=True)
        except SyntaxError:
            continue
        cases.extend((f'{n}:{mask}', mask, text) for mask in spaces)
    rows = FIXED['rows_for'](cases)
    normal = faults = 0
    for tag, mask, text in cases:
        n = int(tag.split(':')[0])
        row = rows[tag]
        env, fault, _, entries, helpers = ORACLE(text, spaces[mask], helper)
        missing = n >= 5 and mask in ('true_empty','stock_builtin','stock_helpers_builtin')
        base = int(mask.startswith('stock'))
        assert (type(fault) is NameError and fault.name == '___assertEqual') if missing else fault is None
        if n >= 3:
            assert env['f'].__kwdefaults__ == {'b':2} and row['globals']['f'] == {'code':0}
        if missing:
            assert not entries and not helpers and len(row['heap']) == base
            PARITY(row, [], [], 'nameError "___assertEqual"')
            faults += 1
        else:
            count = int(n >= 5) + int(n >= 6)
            assert len(entries) == len(helpers) == count
            PARITY(row, [0] * count, ['f','___assertEqual'] * count)
            assert len(row['heap']) == base + 2 * count
            for i, frame in enumerate(entries):
                values = ((1,2),11,22 if i == 0 else 2)
                assert (frame['args'],frame['a'],frame['b']) == values
                actual, rhs = helpers[i]
                assert actual == rhs == values and actual[0] is frame['args']
                address = base + 2*i + 1
                assert check_tuple(row, {'address': address, **row['heap'][address]}, actual) == address - 1
            normal += 1
    assert (len(rows), normal, faults) == (49,37,12)
    print('49 actual-mask observations through line 8: 37 normal and 12 delivered NameErrors per runner')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3,13,5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path)
    options = parser.parse_args()
    controls()
    if options.corpus:
        pinned(options.corpus)
