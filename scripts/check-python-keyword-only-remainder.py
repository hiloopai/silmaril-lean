#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check keyword-only slots and the independent remainder on exact kwonlyargs.py bytes."""

import argparse
import hashlib
from pathlib import Path
import runpy
import sys

KEYS = runpy.run_path(str(Path(__file__).with_name('check-python-keyword-only-formals.py')))
FIXED, ORACLE, PARITY = (KEYS[k] for k in ('FIXED', 'ORACLE', 'PARITY'))


def result_refs(row, name, expected):
    tail, a, b, keywords = expected
    value = row['globals'][name]
    child, left, right, dictionary = value['values']
    assert (left,right) == (a,b) and row['heap'][value['tuple']] == value, value
    assert KEYS['integers'](child['flat']) == list(tail), child
    if tail:
        assert child['address'] < dictionary['dict'] < value['tuple'], value
        assert row['heap'][child['address']] == {'flat': child['flat']}, child
    else:
        assert child == {'flat': []}, child
    assert row['heap'][dictionary['dict']] == [list(pair) for pair in keywords.items()], value
    return child, dictionary


def controls():
    def helper(left, right):
        assert left == right, (left, right)

    space = {'__builtins__': {'___assertEqual': helper}}
    definition = 'def h(*tail,a,b=2,**kw):\n    return (tail,a,b,kw)\n'
    cases = [
        ('named_excluded', definition + 'result=h(b=8,tail=4,a=7,kw=5)\n', ((),7,8,{'tail':4,'kw':5})),
        ('retained_defaults', definition + 'alias=h\n' + definition.replace('b=2','b=8')
         + 'old=alias(a=3)\nresult=h(7,a=3)\n', ((7,),3,8,{})),
        ('alias_index_order', definition + 'alias=h\nd={"z":7,"a":9,"q":2}\ne=d\nd["q"]=8\n'
         'result=alias(2,1,**e,b=4,**{"x":5})\n'
         'tailref=result[-4]\ndictref=result[-1]\n___assertEqual(result[0],(2,1))\n'
         '___assertEqual(result[3],{"z":7,"q":8,"x":5})\n', ((2,1),9,4,{'z':7,'q':8,'x':5})),
        ('display_replacement', definition + 'result=h(**{"z":2,"a":3,"z":8,"a":9})\n', ((),9,2,{'z':8})),
        ('remainder_after_optional_required', 'def h(*tail,a=3,b,**kw):\n    return (tail,a,b,kw)\n'
         'result=h(8,b=7,x=1)\n', ((8,),3,7,{'x':1})),
        ('missing_after_spread', definition + 'result=h(1,2,**{"x":7},**{})\n', [[['x',7]],[]]),
        ('two_missing', definition.replace('b=2','b') + 'result=h(1,x=2)\n', []),
        ('same_group_read_first', definition + 'result=h(1,**{"a":3},a=2,z=absent)\n', [[['a',3]]]),
        ('duplicate_keyword_only', definition + 'result=h(1,**{"a":3},a=2,**absent)\n', [[['a',3]]]),
        ('duplicate_remainder', definition + 'result=h(1,x=2,**{"x":3},**absent)\n', [[['x',3]]]),
        ('nonstring_before_bind', definition + 'result=h(1,**{1:4},**{"z":5})\n', [[[1,4]],[['z',5]]]),
        ('not_mapping_before_bind', definition + 'result=h(1,**3,**absent)\n', []),
        ('positional_read_first', definition + 'result=h(absent,**{missing:4})\n', []),
        ('non_scalar_bound_refusal', definition + 'result=h(1,a="no scalar",**{"x":7})\n', [[['x',7]]]),
        ('index_before_rhs', definition + 'result=h(1,a=5)\n___assertEqual(result[9], (2,))\n', ((1,),5,2,{})),
        ('bare_star_refuses', 'def h(*,a,b=2,**kw):\n    return (a,b,kw)\n', None),
        ('fixed_prefix_refuses', definition.replace('(*tail,','(x,*tail,').replace('(tail,','(x,tail,'), None),
        ('no_keyword_formal_refuses', 'def h(*tail,**kw):\n    return (tail,kw)\n', None),
        ('annotated_mapping_refuses', 'T=1\n' + definition.replace('**kw','**kw: T'), None),
    ]
    messages = {
        'missing_after_spread': "h() missing 1 required keyword-only argument: 'a'",
        'two_missing': "h() missing 2 required keyword-only arguments: 'a' and 'b'",
        'duplicate_keyword_only': "h() got multiple values for keyword argument 'a'",
        'duplicate_remainder': "h() got multiple values for keyword argument 'x'",
        'nonstring_before_bind': 'keywords must be strings',
        'not_mapping_before_bind': 'h() argument after ** must be a mapping, not int',
    }
    rows = FIXED['rows_for']((tag, 'supplied', text) for tag, text, _ in cases)
    for tag, text, expected in cases:
        row = rows[tag]
        env, fault, _, entries, helpers = ORACLE(text, space, helper)
        if tag.endswith('refuses'):
            assert fault is None and 'compiler' in row and not entries and not helpers, (tag,row)
        elif isinstance(expected, tuple):
            assert env['result'] == expected and list(env['result'][3]) == list(expected[3]), tag
            assert env['result'][0] is entries[-1]['tail'] and env['result'][3] is entries[-1]['kw'], tag
            child, dictionary = result_refs(row, 'result', env['result'])
            if tag == 'retained_defaults':
                assert env['old'] == ((),3,2,{}) and env['old'][3] is entries[0]['kw'] and env['old'][3] is not env['result'][3]
                old, old_dict = result_refs(row, 'old', env['old'])
                assert old == {'flat': []} and old_dict != dictionary
                PARITY(row, [0,1], ['alias','h'])
            elif tag == 'alias_index_order':
                assert env['tailref'] is env['result'][0] and env['dictref'] is env['result'][3] and env['d'] is env['e']
                assert row['globals']['tailref'] == child and row['globals']['dictref'] == dictionary
                assert row['globals']['d'] == row['globals']['e'] != dictionary
                assert row['heap'][row['globals']['d']['dict']] == [['z',7],['a',9],['q',8]]
                assert len(helpers) == 2
                PARITY(row, [0], ['alias','___assertEqual','___assertEqual'])
            elif tag == 'index_before_rhs':
                assert type(fault) is IndexError and not helpers and len(row['heap']) == 3
                PARITY(row, [0], ['h'], 'ExceptionClass.indexError')
            else:
                assert fault is None and len(entries) == 1 and not helpers
                PARITY(row, [0], ['h'])
                if tag == 'display_replacement':
                    assert row['heap'][0] == [['z',8],['a',9]] and dictionary['dict'] != 0
        elif tag == 'non_scalar_bound_refusal':
            assert fault is None and len(entries) == 1 and env['result'] == ((1,), 'no scalar', 2, {'x':7})
            PARITY(row, [], [], ('unsupportedTupleElement', '.unsupported'))
            assert row['heap'] == expected and row['globals']['result'] is None
        else:
            assert not entries and not helpers and 'result' not in env, tag
            if tag in messages:
                assert type(fault) is TypeError and str(fault) == messages[tag], (tag,fault)
                PARITY(row, [], [], 'ExceptionClass.typeError')
                FIXED['match_type_error'](row, fault)
            else:
                assert type(fault) is NameError and fault.name == 'absent', (tag,fault)
                PARITY(row, [], [], 'nameError "absent"')
            assert row['heap'] == expected and row['globals']['result'] is None, (tag,row)
    print(f'{len(rows)} separate keyword-only remainder controls passed (including one bounded model refusal)')


def pinned(corpus):
    path = FIXED['PIN'][0].replace('kwarg.py','kwonlyargs.py')
    raw = (corpus / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == KEYS['DIGEST']
    physical = raw.splitlines(keepends=True)
    assert len(physical) == 21
    spaces, helper = FIXED['namespaces'](corpus)
    cases = []
    for n in range(1, len(physical)+1):
        text = b''.join(physical[:n]).decode()
        try:
            compile(text, path, 'exec', dont_inherit=True)
        except SyntaxError:
            continue
        cases.extend((f'{n}:{mask}', mask, text) for mask in spaces)
    rows = FIXED['rows_for'](cases)
    normals = faults = new_normals = new_faults = 0
    for tag, mask, text in cases:
        n = int(tag.split(':')[0])
        row = rows[tag]
        env, fault, _, entries, helpers = ORACLE(text, spaces[mask], helper)
        base = int(mask.startswith('stock'))
        if n >= 5 and mask in ('true_empty','stock_builtin','stock_helpers_builtin'):
            assert type(fault) is NameError and fault.name == '___assertEqual' and not (entries or helpers)
            PARITY(row, [], [], 'nameError "___assertEqual"')
            assert len(row['heap']) == base and row['globals']['g'] is None
            faults += 1
            new_faults += n >= 10
            continue
        assert fault is None
        count = int(n >= 5) + int(n >= 6)
        expected_entries, receipts = [0] * count, ['f','___assertEqual'] * count
        refs = []
        for i, line in enumerate((12,17), 1):
            if n < line:
                break
            value = env[f't{i}']
            assert value == (((1,2),11,22,{'c':33}) if i == 1 else ((1,2,3),1,2,{})), value
            frame = entries[1+i]
            assert value[0] is frame['args'] and value[3] is frame['kwarg']
            child, mapping = result_refs(row, f't{i}', value)
            refs.append((child['address'], mapping['dict']))
            if n >= line + 1:
                origin = row['globals'][f't{i}']['tuple'] + 1
                rhs = row['heap'][origin]
                assert KEYS['integers'](rhs['flat']) == list(value[0]) and rhs['address'] == origin != child['address']
            if n >= line + 4:
                assert row['heap'][row['globals'][f't{i}']['tuple'] + 2] == [list(pair) for pair in value[3].items()]
            expected_entries.append(1)
            receipts += ['g'] + ['___assertEqual'] * min(4,n-line)
        PARITY(row, expected_entries, receipts)
        assert len(entries) == len(expected_entries) and len(helpers) == receipts.count('___assertEqual')
        assert row['globals']['g'] == ({'code':1} if n >= 10 else None), row
        if n == len(physical):
            assert len(row['heap']) == base + 14 and len(receipts) == 14 and len(entries) == 4
            assert len({address for pair in refs for address in pair}) == 4
            assert all(result.startswith('Except.ok ') for _, result in row['receipts'])
        normals += 1
        new_normals += n >= 10
    assert (len(rows),normals,faults,new_normals,new_faults) == (133,85,48,48,36)
    print('133 actual-mask observations: 84 new admissions (48 normal, 36 delivered NameErrors per runner); '
          'whole-file delta: four normals and three delivered NameErrors')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3,13,5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path)
    args = parser.parse_args()
    controls()
    if args.corpus:
        pinned(args.corpus)
