#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential controls for the checked positional generator-function profile."""

import ast
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
BASE = runpy.run_path(str(ROOT / 'scripts/check-python-explicit-range-list.py'))
REPLAY = BASE['REPLAY']
EMIT = BASE['PEER']['PEER']['PEER']['EMIT']
LEAN = BASE['LEAN'].replace('[("___assertEqual", .helper .assertEqual)] ++', '''
      [("___assertEqual", .helper .assertEqual), ("___assertRaises", .helper (.assertRaises .empty)),
       ("StopIteration", .exceptionClass .stopIteration), ("NameError", .exceptionClass .nameError),
       ("next", .builtin (.iterator .next))] ++''')

PROGRAM = '''\
def f(n):
    a = []
    for i in range(n):
        a.append(i)
        yield a
        a.append(9)
        yield a
x = f(2)
'''
CHECKS = {
    'created': ('', [], None),
    'wrong_arity': ('', [], TypeError),
    'first': ('___assertEqual([0], next(x))\n', [[0]], None),
    'suffix': ('''\
___assertEqual([0], next(x))
___assertEqual([0, 9], next(x))
''', [[0, 9]], None),
    'second_pull': ('''\
___assertEqual([0], next(x))
range = None
___assertEqual([0, 9], next(x))
___assertEqual([0, 9, 1], next(x))
''', [[0, 9, 1]], None),
    'exhausted': ('''\
___assertEqual([0], next(x))
___assertEqual([0, 9], next(x))
___assertEqual([0, 9, 1], next(x))
___assertEqual([0, 9, 1, 9], next(x))
___assertRaises(StopIteration, next, x)
___assertRaises(StopIteration, next, x)
''', [[0, 9, 1, 9]], None),
    'late_missing_range': ('next(x)\n', [[]], NameError),
    'closed_after_error': ('''\
___assertRaises(NameError, next, x)
___assertRaises(StopIteration, next, x)
___assertRaises(StopIteration, next, x)
''', [[]], None),
}


def assert_equal(left, right):
    assert left == right


def assert_raises(kind, fn, arg):
    try:
        fn(arg)
    except kind:
        return
    raise AssertionError('callback did not raise')


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    inputs, witnesses = [], {}
    for index, (tag, (suffix, _, error)) in enumerate(CHECKS.items()):
        text = (PROGRAM.replace('x = f(2)', 'x = f()') if tag == 'wrong_arity' else PROGRAM) + suffix
        builtins = {'next': next, 'StopIteration': StopIteration, 'NameError': NameError,
                    '___assertEqual': assert_equal, '___assertRaises': assert_raises}
        with_range = tag not in ('late_missing_range', 'closed_after_error')
        if with_range:
            builtins['range'] = range
        ns = {'__builtins__': builtins}
        try:
            exec(compile(text, f'<{tag}>', 'exec'), ns, ns)
        except NameError as raised:
            assert error is NameError and raised.name == 'range'
        except TypeError as raised:
            assert tag == 'wrong_arity' and 'missing 1 required positional argument' in str(raised)
            assert 'x' not in ns
        else:
            assert error is None
        frame = ns['x'].gi_frame if 'x' in ns else None
        witnesses[tag] = None if frame is None else dict(frame.f_locals)
        _, mark, body = EMIT(ast.parse(text, feature_version=(3, 7)), text).partition('public def pythonSource')
        assert mark
        profile = 'range_full' if with_range else 'range_no_range'
        inputs.append('section\nopen Source\n' + f'private def p{index}' + body.replace(' : Module ', ' : Source.Module ', 1)
                      + f'\n#eval observe "{tag}" "{profile}" p{index}\nend\n')
    rows = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, inputs)
    for tag, row in rows.items():
        _, lists, error = CHECKS[tag]
        ordinary = row['ordinary']
        assert ordinary == row['finite'] and row['prefix_parity'] and ordinary['heap'] == row['heap'], (tag, row)
        assert ordinary['enters'] == [], (tag, row)  # generator resumes are not ordinary call-entry events
        cells = row['heap']['cells']
        if tag == 'wrong_arity':
            assert cells == [37] and row['globals']['x'] is None and witnesses[tag] is None, row
            assert all('positionalArity 1 0' in result for result in (ordinary['completion'], row['seeded'])), row
            continue
        frame = cells[1]
        assert frame.startswith('Silmaril.Languages.Python.Core.Closure.Value.liveIteratorData'), (tag, frame)
        assert ('closedGenerator' in frame) == (witnesses[tag] is None), (tag, frame, witnesses[tag])
        if error is not None:
            assert 'nameError "range"' in ordinary['completion'] and 'nameError "range"' in row['seeded'], (tag, row)
        else:
            assert ordinary['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (tag, row)
        generator_lists = [cell for cell in cells if isinstance(cell, str) and 'Value.flatListData' in cell]
        if lists and lists != [[]]:
            assert len(generator_lists) == 1, (tag, row)
            assert witnesses[tag] is None or witnesses[tag]['a'] == lists[0], (tag, witnesses[tag])
            assert generator_lists[0].count('Value.int ') == len(lists[0]), (tag, generator_lists)
        else:
            assert not generator_lists, (tag, generator_lists)
        if tag == 'created':
            assert witnesses[tag] == {'n': 2} and len(cells) == 2, (witnesses[tag], row)
        if tag in ('late_missing_range', 'closed_after_error'):
            assert len(cells) == 3 and 'Value.flatList' in cells[2], row
        if tag == 'closed_after_error':
            caught = [receipt[2] for receipt in row['receipts'][1:]]
            assert len(caught) == 3 and 'nameError "range"' in caught[0], row
            assert all('ExceptionClass.stopIteration' in value for value in caught[1:]), row
        if tag in ('first', 'suffix', 'second_pull', 'exhausted'):
            current = 1 if tag in ('first', 'suffix') else 2
            assert sum(f'current := {current}, stop := 2' in str(cell) for cell in cells) == 1, (tag, cells)
    print(f'{len(rows)} checked generator-function controls matched CPython 3.13.5')


if __name__ == '__main__':
    main()
