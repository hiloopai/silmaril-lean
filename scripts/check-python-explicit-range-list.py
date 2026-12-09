#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare ordered explicit stock list consumers with CPython 3.13.5."""

import ast
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-linked-list.py'))
REPLAY = PEER['REPLAY']
LEAN = PEER['LEAN'].replace('  if profile == "stock" then', '''  if profile.startsWith "range_" then
    ⟨[], [("___assertEqual", .helper .assertEqual)] ++
      (if profile == "range_no_list" then [] else
        [("list", if profile == "range_bad_list" then .int 7 else .builtin .list)]) ++
      (if profile == "range_no_range" || profile == "range_no_list" then [] else
        [("range", if profile == "range_bad_range" then .int 8 else .builtin .range)])⟩
  else if profile == "stock" then''')

# Count only reached list allocations. Nonstock consumers and the over-limit
# case have an intentional model boundary, not a fabricated Python error.
CASES = {
    'ascending': ('list(range(3)), list(range(0, 3, 1))', 'range_full', None, None, 2),
    'descending': ('list(range(5, -1, -2)), [5, 3, 1]', 'range_full', None, None, 2),
    'empty': ('list(range(9, -3)), []', 'range_full', None, None, 2),
    'exact_limit': ('list(range(64)), list(range(0, 64))', 'range_full', None, None, 2),
    'limit_refusal': ('list(range(65)), list(range(0, 65))', 'range_full', None, 'unsupported', 0),
    'no_list_masks_no_range': ('list(range(3)), []', 'range_no_list', NameError, 'nameError "list"', 0),
    'missing_range': ('list(range(3)), []', 'range_no_range', NameError, 'nameError "range"', 0),
    'zero_step_before_saved_list_invocation': ('list(range(1, 3, 0)), []', 'range_bad_list', ValueError,
                                               'ExceptionClass.valueError', 0),
    'later_argument_error_keeps_first': ('list(range(2)), list(range(1, 3, 0))', 'range_full', ValueError,
                                          'ExceptionClass.valueError', 1),
    'no_stock_range_substitution': ('list(range(3)), []', 'range_bad_range', TypeError, 'unsupported', 0),
    'no_stock_list_substitution': ('list(range(3)), []', 'range_bad_list', TypeError, 'unsupported', 0),
    'missing_outer_masks_no_range': ('list(range(3)), []', 'range_no_range', NameError, 'nameError "missing"', 0),
}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    emit = PEER['PEER']['PEER']['EMIT']
    snippets, python = [], {}
    for index, (name, (arguments, profile, kind, error, _)) in enumerate(CASES.items()):
        outer = 'missing' if name.startswith('missing_outer') else '___assertEqual'
        source = f'marker = 7\n{outer}({arguments})\ntail = 9\n'
        calls = []

        def equal(left, right):
            assert type(left) is type(right) is list and left is not right and left == right
            calls.append(left)

        builtins = {'___assertEqual': equal}
        for spelling, value, shadow in [('range', range, 8), ('list', list, 7)]:
            if profile != f'range_no_{spelling}' and not (name == 'no_list_masks_no_range' and spelling == 'range'):
                builtins[spelling] = shadow if profile == f'range_bad_{spelling}' else value
        env = {'__builtins__': builtins}
        try:
            exec(compile(source, name, 'exec', dont_inherit=True), env)
        except Exception as exc:
            assert type(exc) is kind, (name, exc)
            if isinstance(exc, NameError):
                assert f'nameError "{exc.name}"' == error
            if isinstance(exc, ValueError):
                assert str(exc) == 'range() arg 3 must not be zero'
        else:
            assert kind is None, name
        python[name] = (env, calls)
        _, mark, code = emit(ast.parse(source), source).partition('public def pythonSource')
        assert mark
        snippets.append(f'section\nopen Source\nprivate def p{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{name}" "{profile}" p{index}\nend\n')
    rows = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets)
    assert rows.keys() == CASES.keys()
    for name, row in rows.items():
        _, _, _, error, allocations = CASES[name]
        ordinary = row['ordinary']
        assert ordinary == row['finite'] and row['prefix_parity'], (name, row)
        assert ordinary['heap'] == row['heap'] and ordinary['enters'] == [], (name, row)
        assert ordinary['allocations'] == allocations and len(row['heap']['cells']) == allocations + 1, (name, row)
        assert row['heap']['cells'][0] == 37
        env, calls = python[name]
        assert ordinary['globals']['marker'] == row['globals']['marker'] == env['marker']
        if error is None:
            assert ordinary['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (name, row)
            assert row['globals']['tail'] == env['tail'] and len(calls) == 1
            assert [item[0] for item in row['receipts']] == ['___assertEqual']
            for address, cell in enumerate(row['heap']['cells'][1:], start=1):
                assert f'address := {address}' in cell and 'Value.flatList' in cell
                assert [int(n) for n in re.findall(r'Value\.int (-?\d+)\)', cell)] == calls[0]
        else:
            assert error in ordinary['completion'] and error in row['seeded'], (name, row)
            assert ordinary['globals']['tail'] is None and row['globals']['tail'] is None
            assert row['receipts'] == []
            if allocations == 1:
                assert [int(n) for n in re.findall(r'Value\.int (-?\d+)\)', row['heap']['cells'][1])] == [0, 1]
    print(f'Checked {len(rows)} CPython/Ordinary/Finite/Seeded explicit range-list cases')


if __name__ == '__main__':
    main()
