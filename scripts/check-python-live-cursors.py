#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check reached text and dictionary cursor transitions against CPython 3.13.5."""

import ast
from pathlib import Path
import re
import runpy
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-explicit-range-list.py'))
REPLAY = PEER['REPLAY']
LEAN = PEER['LEAN'].replace('[("___assertEqual", .helper .assertEqual)] ++', '''[
    ("___assertEqual", .helper .assertEqual), ("iter", .builtin (.iterator .iter)),
    ("next", .builtin (.iterator .next)), ("StopIteration", .exceptionClass .stopIteration)] ++''').replace(
    '"x", "tail", "f"', '"x", "tail", "f", "d", "alias", "i", "it", "saved"')

CASES = {
    'codepoints_and_alias': (None, None, r'''
        it = iter('é😀\ud800e\u0301')
        saved = iter(it)
        def f():
            global x
            x = []
            while 1:
                try:
                    value = next(saved)
                except StopIteration:
                    break
                x.append(value)
        f()
    '''),
    'keys_live_order_and_update': (None, None, '''
        d = {3: 2, 1: 4}
        alias = d
        it = iter(alias)
        saved = iter(it)
        alias[3] = 5
        def f():
            global x
            x = []
            for item in saved:
                x.append(item)
        f()
    '''),
    'key_insertion_fault': (RuntimeError, 'ExceptionClass.runtimeError', '''
        d = {3: 2, 1: 4}
        it = iter(d)
        marker = next(it)
        d[4] = 6
        tail = next(it)
    '''),
    'clear_with_attached_cursor': (None, 'unsupported', '''
        d = {3: 2, 1: 4}
        it = iter(d)
        d.clear()
        tail = 1
    '''),
    'range_store_retains_receiver': (None, None, '''
        d = {3: 2}
        alias = d
        for i in range(2, 5):
            alias[i] = None
    '''),
    'range_store_rhs_precedes_receiver': (NameError, 'nameError "missing_rhs"', '''
        for i in range(2, 5):
            missing_target[i] = missing_rhs
        tail = 1
    '''),
    'range_store_empty_skips_store': (None, None, '''
        i = 99
        for i in range(0):
            missing_target[i] = missing_rhs
        tail = 1
    '''),
}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    emitter = PEER['PEER']['PEER']['PEER']['EMIT']
    expected, snippets = {}, []
    for n, (name, (kind, _, source)) in enumerate(CASES.items()):
        text = textwrap.dedent(source).strip() + '\n'
        env = {'__builtins__': {'iter': iter, 'next': next, 'range': range, 'StopIteration': StopIteration}}
        try:
            exec(compile(text, name, 'exec', dont_inherit=True), env)
        except Exception as failure:
            assert type(failure) is kind, (name, failure)
            if kind is NameError:
                assert failure.name == 'missing_rhs'
            if kind is RuntimeError:
                assert str(failure) == 'dictionary changed size during iteration'
        else:
            assert kind is None, name
        expected[name] = env
        _, mark, body = emitter(ast.parse(text), text).partition('public def pythonSource')
        assert mark
        snippets.append(f'section\nopen Source\nprivate def p{n}' + body.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval observe "{name}" "range_full" p{n}\nend\n')
    rows = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets)
    for name, row in rows.items():
        _, error, _ = CASES[name]
        env = expected[name]
        ordinary = row['ordinary']
        assert ordinary == row['finite'] and row['prefix_parity'] and ordinary['heap'] == row['heap'], (name, row)
        if error is None:
            assert ordinary['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (name, row)
        else:
            assert error in ordinary['completion'] and error in row['seeded'], (name, row)
        if name == 'clear_with_attached_cursor':
            # Compact entry state cannot simulate subsequent delete/reinsert history.
            # A model refusal must not look like Python exhaustion or apply the clear.
            assert env['d'] == {} and env['tail'] == 1
            entries = next(c for c in row['heap']['cells'] if 'Value.dictionaryData' in str(c))
            assert 'Value.int 3' in entries and 'Value.int 1' in entries
            assert row['globals']['tail'] is None
            continue
        for binding in ('marker', 'tail', 'i'):
            assert ordinary['globals'][binding] == row['globals'][binding] == env.get(binding), (name, row)
        if 'saved' in env:
            assert env['it'] is env['saved'] and row['globals']['it'] == row['globals']['saved'], (name, row)
            assert sum('Value.liveIteratorData' in str(cell) for cell in row['heap']['cells']) == 1
            assert any('LiveIteratorCursor.exhausted' in str(cell) for cell in row['heap']['cells'])
        if name == 'codepoints_and_alias':
            # Inspect exact numerical points. JSON/Lean String would erase a Python surrogate.
            cells = row['heap']['cells']
            result = next(cell for cell in cells if 'Value.flatListData' in str(cell))
            assert [int(point) for point in re.findall(r'points := \[(\d+)\]', result)] == [ord(c) for c in env['x']]
        if name == 'keys_live_order_and_update':
            assert row['lists']['x']['items'] == list(env['d']) == [3, 1]
            assert row['globals']['d'] == row['globals']['alias']
        if name == 'key_insertion_fault':
            result = ordinary['completion']
            points = re.search(r'points := \[([\d,\s]+)\]', result)
            assert points and ''.join(map(chr, map(int, points[1].split(',')))) == 'dictionary changed size during iteration'
            assert any('invalidDictionarySize' in str(cell) for cell in row['heap']['cells'])
        if name == 'range_store_retains_receiver':
            assert env['d'] is env['alias'] and row['globals']['d'] == row['globals']['alias']
            data = next(c for c in row['heap']['cells'] if 'Value.dictionaryData' in str(c))
            assert [int(n) for n in re.findall(r'Value\.int (\d+)\)', data)] == list(env['d'])
    print(f'Checked {len(rows)} live cursor and range store cases in CPython/Ordinary/Finite/Seeded')


if __name__ == '__main__':
    main()
