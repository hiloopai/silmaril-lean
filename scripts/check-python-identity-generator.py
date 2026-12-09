#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare checked identity generator creation and resume with CPython 3.13.5."""

import ast
import inspect
from pathlib import Path
import runpy
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[1]
BASE = runpy.run_path(str(ROOT / 'scripts/check-python-explicit-range-list.py'))
CASES = {
    'created': (None, '''
        n = 1073741824
        g = (i for i in range(n))
    '''),
    'resume_alias': (None, '''
        i = 37
        n = 3
        g = (i for i in range(n))
        it = iter(g)
        n = 0
        x = next(it)
        tail = next(g)
    '''),
    'exhausted': (StopIteration, '''
        n = 1
        g = (i for i in range(n))
        x = next(g)
        tail = next(g)
    '''),
    'empty_source': (StopIteration, '''
        n = 0
        g = (i for i in range(n))
        x = next(g)
    '''),
    'bad_endpoint': (TypeError, '''
        n = None
        g = (i for i in range(n))
    '''),
}


def main():
    assert sys.version_info[:3] == (3, 13, 5) and sys.implementation.name == 'cpython'
    emit = BASE['PEER']['PEER']['PEER']['EMIT']
    lean = BASE['LEAN'].replace('[("___assertEqual", .helper .assertEqual)] ++', '''[
        ("___assertEqual", .helper .assertEqual), ("iter", .builtin (.iterator .iter)),
        ("next", .builtin (.iterator .next))] ++''').replace(
        '"x", "tail", "f"', '"x", "tail", "f", "g", "n", "i", "it"')
    snippets, states = [], {}
    for idx, (name, (expected, source)) in enumerate(CASES.items()):
        text = textwrap.dedent(source).strip() + '\n'
        env = {'__builtins__': {'range': range, 'iter': iter, 'next': next}}
        try:
            exec(compile(text, name, 'exec', dont_inherit=True), env)
        except Exception as failure:
            assert type(failure) is expected, (name, failure)
        else:
            assert expected is None, name
        states[name] = env
        _, match, body = emit(ast.parse(text), text).partition('public def pythonSource')
        assert match
        snippets.append(f'section\nopen Source\nprivate def p{idx}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{name}" "range_full" p{idx}\nend\n')
    replay = BASE['REPLAY']
    rows = replay['run_batch'](ROOT, replay['PREAMBLE'] + lean, snippets)
    for name, row in rows.items():
        env = states[name]
        ordinary = row['ordinary']
        assert ordinary == row['finite'] and row['prefix_parity'] and ordinary['heap'] == row['heap'], (name, row)
        for key in ('i', 'x', 'tail'):
            assert ordinary['globals'][key] == row['globals'][key] == env.get(key), (name, row)
        cells = row['heap']['cells']
        if name == 'bad_endpoint':
            assert 'typeError' in ordinary['completion'] and 'typeError' in row['seeded'], (name, row)
            assert cells == [37] and row['globals']['g'] is None
            continue
        assert len(cells) == 4 and 'RangeKind.value' in cells[1] and 'RangeKind.iterator' in cells[2], (name, cells)
        assert 'address := 3' in row['globals']['g']
        if name in ('exhausted', 'empty_source'):
            assert 'stopIteration' in ordinary['completion'] and 'stopIteration' in row['seeded'], (name, row)
            assert inspect.getgeneratorstate(env['g']) == 'GEN_CLOSED' and 'closedGenerator' in cells[3]
            assert f'current := {env["n"]}' in cells[2]
        else:
            assert ordinary['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (name, row)
            assert 'rangeGenerator { address := 2 }' in ' '.join(cells[3].split()), cells
            if name == 'created':
                assert inspect.getgeneratorstate(env['g']) == 'GEN_CREATED' and 'none' in cells[3]
                assert 'current := 0' in cells[2] and [event[0] for event in row['receipts']] == ['range']
            else:
                assert env['g'] is env['it'] and row['globals']['g'] == row['globals']['it']
                assert inspect.getgeneratorstate(env['g']) == 'GEN_SUSPENDED' and env['g'].gi_frame.f_locals['i'] == 1
                assert 'current := 2' in cells[2] and 'some 1' in cells[3]
                assert [event[0] for event in row['receipts']] == ['range', 'iter', 'next', 'next']
    print(f'Checked {len(rows)} identity generator cases in CPython/Ordinary/Finite/Seeded')


if __name__ == '__main__':
    main()
