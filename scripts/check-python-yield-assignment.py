#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential CPython 3.13.5 controls for checked yield-result assignments."""

import ast
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
BASE = runpy.run_path(str(ROOT / 'scripts/check-python-function-generator.py'))
REPLAY, EMIT = BASE['REPLAY'], BASE['EMIT']
LEAN = BASE['LEAN'].replace('("NameError", .exceptionClass .nameError),', '''("NameError", .exceptionClass .nameError),
       ("TypeError", .exceptionClass .typeError), ("UnboundLocalError", .exceptionClass .unboundLocalError),''').replace(
    '"x", "tail", "f"', '"x", "tail", "f", "alias"').replace(
    '[("___assertEqual", .helper .assertEqual), ("___assertRaises", .helper (.assertRaises .empty)),',
    '((if profile == "range_no_equal" then [] else [("___assertEqual", .helper .assertEqual)]) ++\n'
    '       [("___assertRaises", .helper (.assertRaises .empty)),').replace(
    '("next", .builtin (.iterator .next))] ++', '("next", .builtin (.iterator .next))]) ++')

PREFIX = '''\
def f():
    a = 7
    a = yield a
    ___assertEqual(a, None)
    a = 9
    yield a
    yield a
x = f()
'''
LOOP = '''\
def f():
    for i in range(2):
        a = yield i
        ___assertEqual(a, None)
        yield 5
x = f()
'''
REJECT = '''\
def reject():
    print('must not enter')
def f():
    a = yield 1
    ___assertEqual(a, None)
    a = reject(a)
    yield a
x = f()
___assertEqual(1, next(x))
'''
CASES = {
    'created': (PREFIX, {}, None, []),
    'pending': (PREFIX + '___assertEqual(7, next(x))\n', {'a': 7}, 0, []),
    'once_across_alias': (PREFIX + '''\
alias = x
___assertEqual(7, next(x))
___assertEqual(9, alias.__next__())
___assertEqual(9, next(x))
''', {'a': 9}, None, []),
    'loop_suffix': (LOOP + '''\
___assertEqual(0, next(x))
___assertEqual(5, next(x))
''', {'i': 0, 'a': None}, None, []),
    'loop_next_item': (LOOP + '''\
___assertEqual(0, next(x))
___assertEqual(5, next(x))
___assertEqual(1, next(x))
''', {'i': 1, 'a': None}, 1, []),
    'arity_closes': (REJECT + '''\
___assertRaises(TypeError, next, x)
___assertRaises(StopIteration, next, x)
''', None, None, ['positionalArity 0 1', 'ExceptionClass.stopIteration']),
    'missing_helper_closes': (REJECT.replace('___assertEqual(1, next(x))', 'next(x)') + '''\
___assertRaises(NameError, next, x)
___assertRaises(StopIteration, next, x)
''', None, None, ['nameError "___assertEqual"', 'ExceptionClass.stopIteration']),
    'argument_error_before_arity': (REJECT.replace('a = reject(a)', 'a = reject(b)\n    b = 4') + '''\
___assertRaises(UnboundLocalError, next, x)
___assertRaises(StopIteration, next, x)
''', None, None, ['unboundLocal', 'ExceptionClass.stopIteration']),
}
# A failed global callee lookup must precede reading the unbound actual.
CASES['callee_first'] = (CASES['argument_error_before_arity'][0].replace('a = reject(b)', 'a = missing(b)').replace(
    '___assertRaises(UnboundLocalError', '___assertRaises(NameError'), None, None,
    ['nameError "missing"', 'ExceptionClass.stopIteration'])


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    snippets = []
    for i, (name, (text, locals_, _, caught)) in enumerate(CASES.items()):
        observed = []

        def expect(kind, fn, arg):
            try:
                fn(arg)
            except kind as error:
                observed.append(error)
                return
            raise AssertionError('expected exception')

        env = {'__builtins__': {'next': next, 'range': range, 'StopIteration': StopIteration,
                                'NameError': NameError, 'TypeError': TypeError, 'UnboundLocalError': UnboundLocalError,
                                '___assertEqual': BASE['assert_equal'], '___assertRaises': expect}}
        profile = 'range_full'
        if name == 'missing_helper_closes':
            del env['__builtins__']['___assertEqual']
            profile = 'range_no_equal'
        exec(compile(text, f'<{name}>', 'exec'), env, env)
        frame = env['x'].gi_frame
        assert (dict(frame.f_locals) if frame is not None else None) == locals_, name
        assert len(observed) == len(caught), name
        if name == 'arity_closes':
            assert str(observed[0]) == 'reject() takes 0 positional arguments but 1 was given'
        if 'alias' in env:
            assert env['alias'] is env['x']
        _, ok, body = EMIT(ast.parse(text, feature_version=(3, 7)), text).partition('public def pythonSource')
        assert ok
        snippets.append('section\nopen Source\n' + f'private def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{name}" "{profile}" p{i}\nend\n')
    rows = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets)
    for name, row in rows.items():
        _, locals_, pending, caught = CASES[name]
        ordinary = row['ordinary']
        assert ordinary == row['finite'] and row['prefix_parity'] and ordinary['heap'] == row['heap'], (name, row)
        assert ordinary['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (name, row)
        assert ordinary['enters'] == [] and 'reject' not in [r[0] for r in row['receipts']], (name, row)
        cells = row['heap']['cells']
        frame = cells[1]
        if locals_ is None:
            assert 'closedGenerator' in frame, (name, row)
        else:
            assert 'functionGenerator' in frame and f'resumeSlot := {"none" if pending is None else f"some {pending}"}' in frame, (name, row)
        if name in ('pending', 'once_across_alias'):
            assert f'locals := [some (Silmaril.Languages.Python.Core.Closure.Generator.Local.int {locals_["a"]})]' in frame
        if name in ('loop_suffix', 'loop_next_item'):
            current = 1 if name == 'loop_suffix' else 2
            assert f'current := {current}, stop := 2' in cells[-1], (name, cells)
        witnesses = [r[2] for r in row['receipts'] if r[2] is not None]
        assert len(witnesses) == len(caught) and all(kind in w for kind, w in zip(caught, witnesses)), (name, row)
        if name == 'once_across_alias':
            assert row['globals']['x'] == row['globals']['alias'] and row['globals']['x'] is not None, row
    print(f'{len(rows)} checked yield-assignment controls matched CPython 3.13.5')


if __name__ == '__main__':
    main()
