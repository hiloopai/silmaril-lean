#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Match bounded same-frame for/else controls against empty CPython 3.13.5."""

import ast
from pathlib import Path
import runpy
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-linked-name-augment.py'))
REPLAY = PEER['REPLAY']
CONTROLS = {
    'continue_exhausts': (None, '''
        def f():
            global marker
            x = 1
            for a in [2, 3]:
                x += 1
                continue
                x = 99
            else:
                marker = x
        f()
        tail = 1
    '''),
    'break_runs_cleanup_not_else': (None, '''
        def f():
            global marker
            for a in (1, 2):
                try:
                    break
                finally:
                    marker = a
            else:
                marker = 91
        f()
        tail = 1
    '''),
    'cleanup_overrides_continue_with_return': (None, '''
        def f():
            global marker
            for a in (1, 2):
                try:
                    continue
                finally:
                    marker = a
                    return 5
            else:
                marker = 91
        assert f() == 5
        tail = 1
    '''),
    'loop_else_exit_belongs_to_outer_loop': (None, '''
        def f():
            global marker
            x = 0
            for a in (1, 2):
                for b in ():
                    pass
                else:
                    x += 1
                    continue
                x = 99
            else:
                marker = x
        f()
        tail = 1
    '''),
    'continue_in_cleanup_overrides_break': (None, '''
        def f():
            global marker
            for a in (1, 2):
                try:
                    break
                finally:
                    continue
            else:
                marker = a
        f()
        tail = 1
    '''),
    'iterable_read_before_any_target_store': ('unboundLocal', '''
        x = 8
        marker = 3
        def f():
            global marker
            for x in x:
                marker = 9
            else:
                marker = 91
        f()
        tail = 1
    '''),
    'source_is_not_reread_after_rebinding': (None, '''
        def f():
            global marker
            s = 'abc'
            x = 0
            for a in s:
                s = 'd'
                x += 1
            else:
                marker = x
        f()
        tail = 1
    '''),
    'reraise_keeps_body_error_and_cleanup_write': ('nameError', '''
        def f():
            global marker
            for a in (1, 2):
                try:
                    return absent_body
                finally:
                    marker = a
                    raise
            else:
                marker = 91
        f()
        tail = 1
    '''),
}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    snippets, before = [], {}
    emit = PEER['PEER']['EMIT']
    for i, (tag, (fault, source)) in enumerate(CONTROLS.items()):
        source = textwrap.dedent(source).strip() + '\n'
        env = {'__builtins__': {}}
        error = None
        try:
            exec(compile(source, tag, 'exec', dont_inherit=True), env)
        except (NameError, UnboundLocalError) as exc:
            error = type(exc).__name__
        assert error == {None: None, 'unboundLocal': 'UnboundLocalError', 'nameError': 'NameError'}[fault], tag
        before[tag] = env
        _, marker, module = emit(ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "empty" p{i}\nend\n')
    results = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + PEER['LEAN'], snippets)
    for tag, (fault, _) in CONTROLS.items():
        row = results[tag]
        assert 'compiler' not in row, (tag, row)
        assert row['ordinary'] == row['finite'] and row['prefix_parity'], (tag, row)
        assert row['ordinary']['heap'] == row['heap'], (tag, row)
        for name in ('x', 'marker', 'tail'):
            reached = row['ordinary']['globals'][name]
            assert reached == row['globals'][name] == before[tag].get(name), (tag, name, reached, row)
        if fault is None:
            assert row['ordinary']['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (tag, row)
        else:
            assert fault in row['ordinary']['completion'] and fault in row['seeded'], (tag, row)
    print(f'Linked for/else: {len(results)} CPython/Ordinary/Finite/Seeded controls matched')


if __name__ == '__main__':
    main()
