#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check supplied lazy range calls against CPython 3.13.5 and all three runners."""

import ast
from pathlib import Path
import re
import runpy
import sys

assert sys.version_info[:3] == (3, 13, 5)
root = Path(__file__).resolve().parents[1]
harness = runpy.run_path(str(root / 'scripts/check-python-explicit-range-list.py'))
replay = harness['REPLAY']
lean = harness['LEAN'].replace('[("___assertEqual", .helper .assertEqual)] ++',
    '[("___assertEqual", .helper .assertEqual), ("iter", .builtin (.iterator .iter)), ("next", .builtin (.iterator .next))] ++')
lean = lean.replace('"x", "tail", "f"', '"x", "tail", "f", "r", "a", "b", "same", "x0", "x1", "x2", "x3", "x4"')
emit = harness['PEER']['PEER']['PEER']['EMIT']

programs = {
  'huge': f'''r = range({2**100})
a = iter(r)
b = iter(r)
same = iter(a)
x0 = next(a)
x1 = next(b)
x2 = next(same)
x3 = next(a)
x4 = next(b)
tail = 9
''',
  'exhausted': '''r = range(5, -1, -2)
a = iter(r)
same = iter(a)
x0 = next(a)
x1 = next(same)
x2 = next(a)
x3 = next(same)
tail = 9
''',
  'invalid': '''r = range(1, 9, 0)
a = iter(r)
tail = 9
''',
  'not_iterator': '''r = range(1)
x0 = next(r)
tail = 9
''',
}
expected_calls = {
    'huge': ['range'] + ['iter'] * 3 + ['next'] * 5,
    'exhausted': ['range'] + ['iter'] * 2 + ['next'] * 4,
    'invalid': ['range'],
    'not_iterator': ['range', 'next'],
}
prepared = []
cp = {}
for i,(tag, source) in enumerate(programs.items()):
    env = {'__builtins__': dict(iter=iter, next=next, range=range)}
    error = None
    try:
        exec(compile(source, tag, 'exec'), env)
    except Exception as exc:
        error = type(exc).__name__
        if error == 'ValueError':
            assert str(exc) == 'range() arg 3 must not be zero'
        if error == 'TypeError':
            assert str(exc) == "'range' object is not an iterator"
    cp[tag] = error, env
    _, mark, code = emit(ast.parse(source), source).partition('public def pythonSource')
    assert mark
    prepared.append(f'section\nopen Source\nprivate def p{i}' + code.replace(' : Module ', ' : Source.Module ', 1)
                    + f'\n#eval observe "{tag}" "range_full" p{i}\nend\n')
rows = replay['run_batch'](root, replay['PREAMBLE'] + lean, prepared)
assert rows.keys() == programs.keys()
for tag,row in rows.items():
    code, env = cp[tag]
    ordinary = row['ordinary']
    assert row['prefix_parity'] and ordinary == row['finite'] and ordinary['heap'] == row['heap'], (tag, row)
    assert ordinary['allocations'] == 0 and ordinary['enters'] == []
    for name in ('x0','x1','x2','x3','x4','tail'):
        assert ordinary['globals'][name] == row['globals'][name] == env.get(name), (tag, name, row)
    assert [call[0] for call in row['receipts']] == expected_calls[tag], (tag, row)
    if tag in ('huge', 'exhausted'):
        def identity(name):
            return int(re.search(r'address := (\d+)', row['globals'][name])[1])
        assert identity('a') == identity('same') != identity('r') and env['same'] is env['a']
        if tag == 'huge':
            assert identity('a') != identity('b') and env['a'] is not env['b']
    if code == 'StopIteration':
        assert 'stopIteration' in ordinary['completion'] and 'stopIteration' in row['seeded']
    elif code == 'ValueError':
        assert 'valueError' in ordinary['completion'] and 'valueError' in row['seeded']
    elif code == 'TypeError':
        assert 'typeError' in ordinary['completion'] and 'typeError' in row['seeded']
    else:
        assert ordinary['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()'
    count = {'huge': 4, 'exhausted': 3, 'invalid': 1, 'not_iterator': 2}[tag]  # includes the sentinel
    assert len(row['heap']['cells']) == count, (tag, row)
    assert row['heap']['cells'][0] == 37 and row['heap']['writes'] == []
print(f'Checked {len(rows)} CPython/Ordinary/Finite/Seeded lazy range cases')
