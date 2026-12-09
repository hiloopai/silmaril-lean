#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Match checked linked tuple display assignments against CPython 3.13.5."""

import ast
from pathlib import Path
import re
import runpy
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-linked-name-augment.py'))
REPLAY = PEER['REPLAY']
CONTROLS = {
    'local_swap': (None, '''
        x = 12
        def f():
            global marker
            x = 3
            y = 4
            x, y = y, x
            assert x == 4
            marker = y
        f()
        tail = 1
    '''),
    'duplicate_destination': (None, '''
        marker = 8
        def f():
            global marker
            marker, marker = 2, marker
        f()
        tail = 1
    '''),
    'cell_and_global_swap': (None, '''
        marker = 8
        def f():
            x = 2
            def g():
                nonlocal x
                global marker
                x, marker = marker, x
            g()
            return x
        assert f() == 8
        tail = 1
    '''),
    'same_heap_reference': (None, '''
        global_x = [1, 2]
        def f():
            global x, marker
            x, marker = global_x, global_x
        f()
    '''),
    'missing_rhs_before_arity_and_writes': ('nameError "first_missing"', '''
        x = 1
        marker = 2
        def f():
            global x, marker
            x, marker = 3, first_missing, later_missing
        f()
        tail = 1
    '''),
    'too_many_before_writes': ('too many values to unpack (expected 2)', '''
        x = 1
        marker = 2
        def f():
            global x, marker
            x, marker = 3, 4, 5
        f()
        tail = 1
    '''),
    'too_few_and_cleanup': ('not enough values to unpack (expected 2, got 1)', '''
        x = 1
        marker = 2
        def f():
            global x, marker
            try:
                x, marker = (3,)
            finally:
                marker = x
        f()
        tail = 1
    '''),
    'one_arity': (None, '''
        marker = 8
        def f():
            global marker
            (marker,) = (2,)
        f()
    '''),
    'unbound_target_is_not_a_global_read': ('unboundLocal', '''
        x = 11
        def f():
            x, y = x, later_missing
        f()
    '''),
    'refuse_materialized_iterable': ('compiler', '''
        def f(pair):
            x, y = pair
    '''),
    'refuse_nested_targets': ('compiler', '''
        def f():
            x, (y, z) = 1, (2, 3)
        f()
    '''),
}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    snippets, stock = [], {}
    emit = PEER['PEER']['EMIT']
    for i, (tag, (fault, source)) in enumerate(CONTROLS.items()):
        source = textwrap.dedent(source).strip() + '\n'
        env = {'__builtins__': {}}
        error = None
        try:
            exec(compile(source, tag, 'exec', dont_inherit=True), env)
        except (NameError, ValueError) as exc:
            error = str(exc)
            if fault == 'unboundLocal':
                assert type(exc) is UnboundLocalError and "'x'" in error, (tag, error)
        if fault is None or fault == 'compiler':
            assert error is None, (tag, error)
        elif fault.startswith('nameError'):
            assert error == "name 'first_missing' is not defined", (tag, error)
        elif fault == 'unboundLocal':
            assert error is not None, tag
        else:
            assert error == fault, (tag, error)
        stock[tag] = env
        _, marker, module = emit(ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "empty" p{i}\nend\n')
    results = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + PEER['LEAN'], snippets)
    for tag, (fault, _) in CONTROLS.items():
        row = results[tag]
        if fault == 'compiler':
            assert 'compiler' in row, (tag, row)
            continue
        assert 'compiler' not in row, (tag, row)
        assert row['ordinary'] == row['finite'] and row['prefix_parity'], (tag, row)
        assert row['ordinary']['heap'] == row['heap'], (tag, row)
        for name in ('global_x', 'x', 'marker', 'tail'):
            reached = row['ordinary']['globals'][name]
            assert reached == row['globals'][name], (tag, name, reached, row)
            if tag == 'same_heap_reference' and name != 'tail':
                assert stock[tag][name] is stock[tag]['global_x']
                assert reached == row['globals']['global_x'] and '.flatList' in reached, (name, row)
                assert len(row['heap']['cells']) == 2, row  # one harness sentinel and one list
            else:
                assert reached == stock[tag].get(name), (tag, name, reached, row)
        if fault is None:
            assert row['ordinary']['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (tag, row)
        else:
            for completion in (row['ordinary']['completion'], row['seeded']):
                if fault.startswith('nameError') or fault == 'unboundLocal':
                    assert fault in completion, (tag, row)
                else:
                    match = re.search(r'points := \[([\d,\s]+)\]', completion)
                    assert '.valueError' in completion and match, (tag, row)
                    assert ''.join(chr(int(p)) for p in match[1].split(',')) == fault, (tag, row)
    print(f'Linked parallel assignment: {len(results)} CPython/Ordinary/Finite/Seeded controls matched')


if __name__ == '__main__':
    main()
