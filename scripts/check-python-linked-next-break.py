#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the named next-handler / loop boundary against CPython 3.13.5."""

import ast
from pathlib import Path
import re
import runpy
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-linked-list.py'))
REPLAY = PEER['REPLAY']
LEAN = PEER['LEAN'].replace('  if profile == "stock" then', '''  if profile.startsWith "next_" then
    ⟨[], [("iter", .builtin (.iterator .iter)), ("range", .builtin .range), ("NameError", .exceptionClass .nameError),
      ("TypeError", .exceptionClass .typeError)] ++
      (if profile == "next_missing_callee" then [] else [("next", .builtin (.iterator .next))]) ++
      (if profile == "next_missing_filter" || profile == "next_missing_callee" then []
        else if profile == "next_tuple_filter" then [("StopIteration", .exceptionTypeTuple [.typeError, .stopIteration])]
        else [("StopIteration", .exceptionClass .stopIteration)])⟩
  else if profile == "stock" then''')

PREFIX = '''
    def f():
        global x, global_x, marker, StopIteration
        x = [1, 2]
        global_x = []
        it = iter(x)
        marker = 4
'''
LOOP = '''
        while 1:
            try:
                item = next(it)
            except StopIteration:
                break
            global_x.append(item)
        else:
            global_x.append(99)
        tail_local = 7
        marker = tail_local
    f()
    tail = 8
'''

CONTROLS = {
    'exhaustion_break': (PREFIX + LOOP.replace('marker = tail_local', 'marker = item'), 'next_stock', None, None),
    'tuple_filter_at_live_name': (PREFIX + LOOP, 'next_tuple_filter', None, None),
    'lazy_filter': (PREFIX + LOOP.replace('while 1:', 'n = 1\n        while n > 0:').replace(
        'global_x.append(item)', 'global_x.append(item)\n            n -= 1'), 'next_missing_filter', None, None),
    'missing_filter_after_detach': (PREFIX + LOOP, 'next_missing_filter', NameError, 'nameError "StopIteration"'),
    'range_exhaustion_break': (PREFIX.replace('it = iter(x)', 'r = range(2)\n        it = iter(r)') + LOOP,
        'next_stock', None, None),
    'range_filter_error_after_exhaustion': (PREFIX.replace('it = iter(x)', 'r = range(2)\n        it = iter(r)') + LOOP,
        'next_missing_filter', NameError, 'nameError "StopIteration"'),
    'range_filter_mismatch': (PREFIX.replace('it = iter(x)', 'r = range(2)\n        it = iter(r)') + LOOP.replace(
        'global_x.append(item)', 'global_x.append(item)\n            StopIteration = TypeError'),
        'next_stock', StopIteration, '.stopIteration'),
    'callee_then_filter_lookup': (PREFIX + LOOP, 'next_missing_callee', NameError, 'nameError "StopIteration"'),
    'live_nonmatch': (PREFIX + LOOP.replace('global_x.append(item)',
        'global_x.append(item)\n            StopIteration = TypeError'), 'next_stock', StopIteration, '.stopIteration'),
    'invalid_filter': (PREFIX + LOOP.replace('global_x.append(item)',
        'global_x.append(item)\n            StopIteration = 1'), 'next_stock', TypeError, 'invalidHandlerClass'),
    'non_iterator_is_not_exhaustion': (PREFIX.replace('it = iter(x)', 'it = x') + LOOP,
        'next_stock', TypeError, 'ExceptionClass.typeError'),
    'matching_other_error': (PREFIX.replace('it = iter(x)', 'it = x') +
        LOOP.replace('except StopIteration:', 'except TypeError:'), 'next_stock', None, None),
    'handler_does_not_cover_suffix': (PREFIX + LOOP.replace('global_x.append(item)',
        'global_x.append(absent)').replace('except StopIteration:', 'except NameError:'),
        'next_stock', NameError, 'nameError "absent"'),
    'nearest_loop_and_cleanup': (PREFIX + '''
        for outer in 'ab':
            while 1:
                try:
                    try:
                        item = next(it)
                    except StopIteration:
                        break
                    global_x.append(item)
                finally:
                    global_x.append(3)
            global_x.append(4)
        else:
            global_x.append(5)
    f()
    tail = 8
''', 'next_stock', None, None),
}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    emit = PEER['PEER']['PEER']['EMIT']
    snippets, reference, errors = [], {}, {}
    for index, (name, (raw, profile, kind, _)) in enumerate(CONTROLS.items()):
        source = textwrap.dedent(raw).strip() + '\n'
        builtins = {'iter': iter, 'range': range, 'NameError': NameError, 'TypeError': TypeError}
        if profile != 'next_missing_callee':
            builtins['next'] = next
        if profile not in ('next_missing_callee', 'next_missing_filter'):
            builtins['StopIteration'] = (TypeError, StopIteration) if profile == 'next_tuple_filter' else StopIteration
        env = {'__builtins__': builtins}
        try:
            exec(compile(source, name, 'exec', dont_inherit=True), env)
        except Exception as exc:
            assert type(exc) is kind, (name, exc)
            errors[name] = str(exc)
            if isinstance(exc, NameError):
                assert exc.name == ('absent' if name == 'handler_does_not_cover_suffix' else 'StopIteration')
            if name == 'callee_then_filter_lookup':
                assert isinstance(exc.__context__, NameError) and exc.__context__.name == 'next'
        else:
            assert kind is None, name
        reference[name] = env
        _, marker, module = emit(ast.parse(source), source).partition('public def pythonSource')
        assert marker, name
        snippets.append(f'section\nopen Source\nprivate def p{index}' + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{name}" "{profile}" p{index}\nend\n')
    observed = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets)
    for name, row in observed.items():
        assert row.get('ordinary') == row.get('finite') and row.get('prefix_parity'), (name, row)
        ordinary = row['ordinary']
        assert ordinary['heap'] == row['heap'] and ordinary['lists'] == row['lists'], (name, row)
        assert row['globals'] == ordinary['globals'], (name, row)
        match = CONTROLS[name][3]
        if match is None:
            assert ordinary['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (name, row)
            assert row['receipts'][0][1].startswith('Except.ok'), (name, row)
        else:
            assert match in ordinary['completion'] and match in row['seeded'], (name, row)
            assert match in row['receipts'][0][1], (name, row)
        assert [call[0] for call in row['receipts']] == ['f'], (name, row)
        if name == 'non_iterator_is_not_exhaustion':
            for completion in (ordinary['completion'], row['seeded']):
                points = re.search(r'points := \[([\d,\s]+)\]', completion)
                assert points and ''.join(map(chr, map(int, points[1].split(',')))) == errors[name], (name, row)
        if name in {'exhaustion_break', 'tuple_filter_at_live_name', 'missing_filter_after_detach', 'live_nonmatch', 'invalid_filter',
                    'nearest_loop_and_cleanup'}:
            assert any('ListIteratorCursor.exhausted' in str(cell) for cell in row['heap']['cells']), (name, row)
        if name.startswith('range_'):
            cursors = [cell for cell in row['heap']['cells'] if 'RangeKind.iterator' in str(cell)]
            assert len(cursors) == 1 and 'current := 2, stop := 2' in cursors[0], (name, row)
        for binding in ('marker', 'tail'):
            assert row['globals'][binding] == reference[name].get(binding), (name, row)
        for binding in ('x', 'global_x'):
            assert row['lists'][binding]['items'] == reference[name][binding], (name, row)
    print(f'Checked {len(observed)} CPython/Ordinary/Finite/Seeded named next-handler cases')


if __name__ == '__main__':
    main()
