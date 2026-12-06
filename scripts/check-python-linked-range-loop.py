#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare reached linked range loops with CPython 3.13.5."""

import ast
from pathlib import Path
import runpy
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-explicit-range-list.py'))
REPLAY = PEER['REPLAY']
LEAN = PEER['LEAN'].replace('[("___assertEqual", .helper .assertEqual)] ++',
    '[("___assertEqual", .helper .assertEqual), ("iter", .builtin (.iterator .iter)), ("next", .builtin (.iterator .next))] ++')

CASES = {
    'break_alias': (None, 2, '''
        r = range(1073741824)
        it = iter(r)
        saved = iter(it)
        def f():
            global marker
            for i in it:
                marker = i
                break
            else:
                marker = 99
        f()
        tail = next(saved)
    '''),
    'continue_and_else': (None, 0, '''
        r = range(4, 0, -1)
        def f():
            global x, marker
            x = []
            n = 1
            for i in r:
                if n > 0:
                    n -= 1
                    continue
                x.append(i)
            else:
                marker = 7
        f()
    '''),
    'return_alias': (None, 10, '''
        r = range(6, 12, 2)
        it = iter(r)
        def f():
            global marker
            for i in it:
                marker = i
                return i
            else:
                marker = 91
                return marker
        f()
        tail = next(it)
    '''),
    'body_failure_retains_position': ('nameError "absent"', 1, '''
        r = range(1073741824)
        it = iter(r)
        def f():
            global x, marker
            x = []
            for i in it:
                marker = i
                x.append(absent)
            else:
                marker = 99
        f()
        tail = 9
    '''),
}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    emit = PEER['PEER']['PEER']['PEER']['EMIT']
    snippets, cp = [], {}
    for i, (tag, (fault, _, code)) in enumerate(CASES.items()):
        text = textwrap.dedent(code).strip() + '\n'
        env = {'__builtins__': dict(range=range, iter=iter, next=next)}
        try:
            exec(compile(text, tag, 'exec', dont_inherit=True), env)
        except NameError as error:
            assert fault == f'nameError "{error.name}"'
        else:
            assert fault is None
        cp[tag] = env
        _, mark, body = emit(ast.parse(text), text).partition('public def pythonSource')
        assert mark
        snippets.append(f'section\nopen Source\nprivate def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "range_full" p{i}\nend\n')
    rows = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets)
    assert rows.keys() == CASES.keys()
    for tag, row in rows.items():
        fault, cursor, _ = CASES[tag]
        ordinary = row['ordinary']
        assert ordinary == row['finite'] and row['prefix_parity'] and ordinary['heap'] == row['heap'], (tag, row)
        assert len(ordinary['enters']) == 1 and [r[0] for r in row['receipts']].count('f') == 1
        for name in ('marker', 'tail'):
            assert ordinary['globals'][name] == row['globals'][name] == cp[tag].get(name), (tag, row)
        expected = cp[tag].get('x')
        if expected is not None:
            assert row['lists']['x']['items'] == expected, (tag, row)
        storage = [cell for cell in row['heap']['cells'] if 'RangeKind.iterator' in str(cell)]
        assert len(storage) == 1 and f'current := {cursor}' in storage[0], (tag, row)
        if tag == 'return_alias':
            returned = next(item[1] for item in row['receipts'] if item[0] == 'f')
            assert 'Value.int 6' in returned, (tag, row)
        if fault is None:
            assert ordinary['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (tag, row)
        else:
            assert fault in ordinary['completion'] and fault in row['seeded'], (tag, row)
    print(f'Checked {len(rows)} CPython/Ordinary/Finite/Seeded linked range loop cases')


if __name__ == '__main__':
    main()
