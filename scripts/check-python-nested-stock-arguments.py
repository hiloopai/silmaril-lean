#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential checks for ordered stock iterator and explicit list arguments."""

import ast
from pathlib import Path
import runpy
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-linked-list.py'))
REPLAY = PEER['REPLAY']
LEAN = PEER['LEAN'].replace('  if profile == "stock" then', '''  if profile.startsWith "ordered_" then
    ⟨[], [("___assertEqual", .helper .assertEqual)] ++
      (if profile == "ordered_no_iter" then [] else [("iter", .builtin (.iterator .iter))]) ++
      (if profile == "ordered_no_list" then [] else [("list", .builtin .list)]) ++
      (if profile == "ordered_no_range" then [] else [("range", .builtin .range)])⟩
  else if profile == "stock" then''')

BODY = '''
    marker = 7
    def f(it, expected):
        global x, marker
        x = []
        for value in it:
            x.append(value)
        marker = 8
        ___assertEqual(x, expected)
'''
CALL = 'f(iter((1, 2, 3)), list(range(1, 4)))\ntail = 9\n'

CONTROLS = {
    'entered': (CALL, 'ordered_full', None, None, 3, 1),
    'negative_stride': ('f(iter((5, 3, 1)), list(range(5, 0, -2)))\ntail = 9\n',
                        'ordered_full', None, None, 3, 1),
    'outer_lookup_first': (CALL.replace('f(', 'missing('), 'ordered_no_iter', NameError, 'nameError "missing"', 1, 0),
    'first_argument_masks_second': (CALL, 'ordered_no_iter', NameError, 'nameError "iter"', 1, 0),
    'list_lookup_before_its_argument': (CALL, 'ordered_no_list', NameError, 'nameError "list"', 2, 0),
    'range_lookup_preserves_first_iterator': (CALL, 'ordered_no_range', NameError, 'nameError "range"', 2, 0),
    'zero_step_preserves_first_iterator': (CALL.replace('range(1, 4)', 'range(1, 4, 0)'),
                                           'ordered_full', ValueError, 'ExceptionClass.valueError', 2, 0),
}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    emit = PEER['PEER']['PEER']['EMIT']
    snippets, stock, entered = [], {}, {}
    for index, (name, (call, profile, kind, failure, _, _)) in enumerate(CONTROLS.items()):
        source = textwrap.dedent(BODY).lstrip() + call
        builtins = {'___assertEqual': lambda l, r: None if l == r else (_ for _ in ()).throw(AssertionError())}
        for spelling, value in [('iter', iter), ('list', list), ('range', range)]:
            if profile != 'ordered_no_' + spelling:
                builtins[spelling] = value
        env = {'__builtins__': builtins}
        entry = []

        def trace(frame, event, _):
            if event == 'call' and frame.f_code.co_filename == name and frame.f_code.co_name == 'f':
                entry.append(frame.f_code.co_name)
            return trace

        previous = sys.gettrace()
        try:
            sys.settrace(trace)
            exec(compile(source, name, 'exec', dont_inherit=True), env)
        except Exception as exc:
            assert type(exc) is kind, (name, exc)
            if isinstance(exc, NameError):
                assert f'nameError "{exc.name}"' == failure
            if isinstance(exc, ValueError):
                assert str(exc) == 'range() arg 3 must not be zero'
        else:
            assert kind is None, name
        finally:
            sys.settrace(previous)
        stock[name], entered[name] = env, entry
        _, mark, module = emit(ast.parse(source), source).partition('public def pythonSource')
        assert mark, name
        snippets.append(f'section\nopen Source\nprivate def p{index}' + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{name}" "{profile}" p{index}\nend\n')
    rows = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets)
    assert rows.keys() == CONTROLS.keys(), rows.keys()
    for name, row in rows.items():
        _, _, _, fail, cells, entries = CONTROLS[name]
        assert 'ordinary' in row and row['ordinary'] is not None, (name, row)
        ordinary = row['ordinary']
        assert ordinary == row['finite'] and row['prefix_parity'], (name, row)
        assert ordinary['heap'] == row['heap'] and ordinary['lists'] == row['lists'], (name, row)
        assert len(ordinary['enters']) == entries and len(row['heap']['cells']) == cells + int(entries != 0), (name, row)
        assert [item[0] for item in row['receipts']] == entered[name] == ['f'] * entries, (name, row)
        assert ordinary['allocations'] == 2 * entries, (name, row)
        assert ordinary['globals']['f'] == row['globals']['f'] and callable(stock[name]['f']), (name, row)
        for binding in ('marker', 'tail'):
            assert ordinary['globals'][binding] == row['globals'][binding] == stock[name].get(binding), (name, row)
        reached = row['lists']['x']
        if fail is None:
            assert ordinary['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (name, row)
            assert reached['items'] == stock[name]['x'], (name, row)
            assert any('tupleIteratorData []' in str(cell) for cell in row['heap']['cells']), (name, row)
        else:
            assert fail in ordinary['completion'] and fail in row['seeded'] and reached is None, (name, row)
            if cells == 2:
                assert any('tupleIteratorData' in str(cell) for cell in row['heap']['cells']), (name, row)
    print(f'Checked {len(rows)} CPython/Ordinary/Finite/Seeded ordered stock argument cases')


if __name__ == '__main__':
    main()
