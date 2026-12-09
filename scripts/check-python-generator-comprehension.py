#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check retained while loops and the exact identity-list consumer (CPython 3.13.5)."""

import argparse
import ast
import hashlib
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
R = runpy.run_path(str(ROOT / 'scripts/replay-python-legacy.py'))
EMIT = runpy.run_path(str(ROOT / 'tools/python-source/source_ast.py'))['emit']
PIN = ('tests/python/programs/original/lambda-py/python-reference/generators/gen-list.py',
       '6dc7fb901b26b85defc2319e6432633cd3174532e43947fc56556ad18762e30b')
MASKS = ('true_empty', 'legacy_builtin', 'legacy_preamble', 'stock_builtin', 'stock_preamble',
         'stock_helpers_builtin', 'stock_helpers_preamble')

LEAN = R['SUPPLEMENTAL'].split('private def result')[0] + r'''
private def spaceFor (mask : String) : Namespace :=
  let placement := if mask.endsWith "preamble" then Seeded.SeedPlacement.preamble else .builtin
  if mask.startsWith "stock_helpers" then withHelpers placement
  else if mask.startsWith "stock" then stock placement
  else if mask.startsWith "legacy" then Seeded.legacySeed placement
  else if mask == "supplied" then ⟨[("next", .builtin (.iterator .next)),
    ("StopIteration", .exceptionClass .stopIteration), ("___assertEqual", .helper .assertEqual),
    ("___assertRaises", .helper (.assertRaises .empty))], []⟩
  else .empty

private def names : List String := ["f", "item", "iter", "next", "tail", "x"]

private def cells (heap : Core.Closure.Heap) : Json :=
  toJson ((List.range heap.next).map (fun n => (heap.contents n).map reprStr))

private def bindings (lookup : String → Option Core.Closure.Value) : Json :=
  Json.mkObj (names.map (fun name => (name, toJson ((lookup name).map reprStr))))

private def view {scope : Source.Scope} (state : State scope) : Json :=
  match state with
  | .finished session completion => Json.mkObj [("completion", toJson (reprStr completion)),
      ("heap", cells session.heap), ("globals", bindings session.globals)]
  | _ => toJson ("not finished" : String)

private def observe (tag mask : String) (source : Source.Module) : IO Unit := do
  let data := match compile source with
  | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
  | .ok compiled => Id.run do
    let space := spaceFor mask
    let captured := mask.startsWith "stock"
    let key name : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)
    let (object, heap) := if captured then Core.Closure.Heap.empty.allocate (.namespaceDictionaryData
      [(key "__name__", .atom (.text (Core.Text.ofString "builtins"))), (key "__build_class__", .buildClass)])
      else (⟨0⟩, Core.Closure.Heap.empty)
    let owned := if captured then some ⟨object.address⟩ else none
    let context : Seeded.CallContext := { heap, table := compiled.table, fuel := 512, frameBuiltins := owned }
    let actual := { (Seeded.callbackSession space heap) with globals := Seeded.generatorGlobals space context }
    let start := State.ready actual compiled.instructions
    let rows := compiled.entries.zipIdx.foldl
      (fun (rows : Core.Closure.Finite.Executor.CodeRows) (entry, key) => rows.insert key entry) ∅
    let ordinary n := view (runPrefix compiled.table n start).2
    let finite n := view (runPrefixFinite rows n start).2
    let reached := if captured then Seeded.runWithFrameBuiltins space compiled heap ⟨object.address⟩
      else Seeded.run space compiled heap
    return Json.mkObj [("ordinary", ordinary 128), ("finite", finite 128),
      ("parity", toJson ((List.range 32).all fun n => ordinary n == finite n)),
      ("seeded", toJson (reprStr reached.completion)), ("heap", cells reached.heap),
      ("globals", bindings (fun name => (reached.residual.lookupGlobal name).bind Seeded.ordinaryValue?)),
      ("calls", toJson (reached.calls.map (fun call =>
        (call.callee, reprStr call.observation.result, call.observation.caught.map reprStr))))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''

WHILE = '''def f():
    n = 1
    while n < 4:
        yield n
        n += 1
'''


def assert_raises(kind, fn, arg):
    try:
        fn(arg)
    except kind:
        return
    raise AssertionError('callback did not raise')


def run_cpython(source, mask, capture_limit=None, initial=None):
    def helper(a, b):
        assert a == b

    if initial is not None:
        env = dict(initial, __builtins__=dict(initial['__builtins__']))
    elif mask == 'supplied':
        env = {'__builtins__': {}, 'next': next, 'StopIteration': StopIteration,
               '___assertEqual': helper, '___assertRaises': assert_raises}
    else:
        legacy = {'___assertEqual': helper, '___assertRaises': assert_raises, 'AssertionError': AssertionError}
        expanded = {'___assertTrue': lambda value: helper(value, True)} if mask.startswith('stock_helpers') else {}
        capture = {'__name__': 'builtins', '__build_class__': __build_class__} if mask.startswith('stock') else {}
        env = {'__builtins__': capture}
        if mask.startswith('stock'):
            env['__name__'] = '__main__'
        if mask.endswith('preamble'):
            env.update(legacy | expanded)
        elif mask == 'legacy_builtin':
            capture.update(legacy)
    code = compile(source, '<identity-list>', 'exec', dont_inherit=True)
    trace = []

    class HostCutoff(Exception):
        pass

    def hook(frame, event, arg):
        if frame.f_code is code or frame.f_code.co_name == 'f':
            assert frame.f_builtins is env['__builtins__']
        if frame.f_code.co_name == 'f' and event in ('call', 'return'):
            trace.append((event, frame.f_locals.get('n'), arg))
            if event == 'call' and capture_limit and len(trace) > capture_limit * 2:
                raise HostCutoff
        return hook

    try:
        sys.settrace(hook)
        exec(code, env)
    except Exception as error:
        return type(error).__name__, env, trace
    finally:
        sys.settrace(None)
    return 'normal', env, trace


def snippet(index, tag, mask, text):
    _, mark, body = EMIT(ast.parse(text, feature_version=(3, 7)), text).partition('public def pythonSource')
    assert mark
    return (f'section\nopen Source\nprivate def p{index}' + body.replace(' : Module ', ' : Source.Module ', 1)
            + f'\n#eval observe "{tag}" "{mask}" p{index}\nend\n')


def rows_for(cases):
    snippets = [snippet(i, name, mask, text) for i, (name, mask, text) in enumerate(cases)]
    result = {}
    for i in range(0, len(snippets), 14):
        result.update(R['run_batch'](ROOT, R['PREAMBLE'] + LEAN, snippets[i:i+14]))
    return result


def lists(row):
    return [[int(i) for i in re.findall(r'Value\.int (-?\d+)\)', cell)] for cell in row['heap']
            if cell and re.match(r'[^\n]*\.Value\.flatList(?:Data)?\s', cell)]


def match_projection(row, error):
    assert row['ordinary'] == row['finite'] and row['parity'] and row['ordinary']['heap'] == row['heap'], row
    if error is None:
        assert row['seeded'] == 'Except.ok ()' and row['ordinary']['completion'].endswith('.normal'), row
    else:
        assert error in row['seeded'] and error in row['ordinary']['completion'], row


def controls():
    cases = {
        'shadow': (WHILE + 'item = 7\niter = 0\nnext = 0\nassert [item for item in f()] == [1,2,3]\n',
                   'true_empty', 'normal', None, [[1, 2, 3], [1, 2, 3]], ['f']),
        'cursor': (WHILE + 'x = f()\nassert [item for item in x] == [1,2,3]\nassert [item for item in x] == []\n',
                   'true_empty', 'normal', None, [[1, 2, 3], [1, 2, 3], [], []], ['f']),
        'false_guard': (WHILE.replace('n < 4', 'n < 1') + 'assert [item for item in f()] == []\n',
                        'true_empty', 'normal', None, [[], []], ['f']),
        'guard_unbound': ('def f():\n    while lhs < rhs:\n        yield 1\n    lhs = 0\n    rhs = 0\n'
                          'assert [item for item in f()] == []\ntail = 9\n',
                          'true_empty', 'UnboundLocalError', 'unboundLocal 0', [[]], ['f']),
        'next_suffix': (WHILE + '    yield n\nx = f()\n___assertEqual(1, next(x))\n'
                        '___assertEqual(2, next(x))\n___assertEqual(3, next(x))\n___assertEqual(4, next(x))\n'
                        '___assertRaises(StopIteration, next, x)\n___assertRaises(StopIteration, next, x)\n',
                        'supplied', 'normal', None, [], ['f'] + ['next', '___assertEqual'] * 4 + ['___assertRaises'] * 2),
        'effects': (WHILE.replace('    while', '    a = []\n    while').replace('        yield n',
                    '        a.append(n)\n        yield n\n        a.append(9)') + 'assert [item for item in f()] == [1,2,3]\n',
                    'true_empty', 'normal', None, [[1,2,3], [1,9,2,9,3,9], [1,2,3]], ['f']),
        'false_assertion': (WHILE + 'assert [item for item in f()] == [1,2]\ntail = 9\n',
                            'true_empty', 'AssertionError', 'assertionError', [[1, 2, 3], [1, 2]], ['f']),
        'body_fault': (WHILE.replace('        n += 1', '        yield unset\n        unset = 9\n        n += 1') +
                       'assert [item for item in f()] == [1,2,3]\ntail = 9\n',
                       'true_empty', 'UnboundLocalError', 'unboundLocal', [[1]], ['f']),
        'missing': ('assert [item for item in next()] == []\ntail = 9\n',
                    'stock_builtin', 'NameError', 'nameError "next"', [], []),
        'noniterable': ('x = 4\nassert [item for item in x] == []\ntail = 9\n',
                        'true_empty', 'TypeError', 'typeError', [], []),
        'fuel': (WHILE.replace('        n += 1\n', '') + 'assert [item for item in f()] == []\ntail = 9\n',
                 'true_empty', 'HostCutoff', 'unsupported', [[1] * 65], ['f']),
    }
    rows = rows_for((name, case[1], case[0]) for name, case in cases.items())
    for name, (source, mask, completion, error, expected_lists, receipts) in cases.items():
        actual, env, trace = run_cpython(source, mask, 65 if name == 'fuel' else None)
        assert actual == completion, (name, actual, env, trace)
        row = rows[name]
        match_projection(row, error)
        assert lists(row) == expected_lists and [call[0] for call in row['calls']] == receipts, (name, row)
        assert row['globals']['tail'] is None, (name, row)
        if name == 'shadow':
            assert env['item'] == 7 and row['globals']['item'].endswith('Value.int 7')
        else:
            assert 'item' not in env and row['globals']['item'] is None
        if name == 'fuel':
            assert 'whileSuffix' in row['heap'][0] and not any('closedGenerator' in cell for cell in row['heap'])
        if name in ('cursor', 'body_fault', 'next_suffix', 'false_guard', 'guard_unbound'):
            assert 'closedGenerator' in row['heap'][0], (name, row)
        if name == 'next_suffix':
            assert all('ExceptionClass.stopIteration' in call[1][1] for call in row['calls'][-2:]), row
        if name == 'guard_unbound':
            assert trace == [('call', None, None), ('return', None, None)], trace
    print(f'{len(rows)} checked generator/comprehension differential controls passed')


def pinned(corpus):
    path, sha = PIN
    raw = (corpus / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers']
    legacy = helpers(corpus)
    extra = helpers(corpus, names=('___assertTrue', '___assertFalse', '___assertIs', '___assertIsNot',
                                  '___assertIn', '___assertNotIn', '___assertFail'))
    capture = {'__name__': 'builtins', '__build_class__': __build_class__}
    profiles = {
        'true_empty': {'__builtins__': {}},
        'legacy_builtin': {'__builtins__': dict(legacy, AssertionError=AssertionError)},
        'legacy_preamble': {'__builtins__': {'AssertionError': AssertionError}, **legacy},
        'stock_builtin': {'__builtins__': capture, '__name__': '__main__'},
        'stock_preamble': {'__builtins__': capture, '__name__': '__main__', **legacy},
        'stock_helpers_builtin': {'__builtins__': capture, '__name__': '__main__'},
        'stock_helpers_preamble': {'__builtins__': capture, '__name__': '__main__', **legacy, **extra},
    }
    cases, expected = [], {}
    for n in range(1, len(raw.splitlines()) + 1):
        prefix = b''.join(raw.splitlines(keepends=True)[:n]).decode()
        try:
            compile(prefix, path, 'exec', dont_inherit=True)
        except SyntaxError:
            continue
        for mask in MASKS:
            tag = f'{n}:{mask}'
            cases.append((tag, mask, prefix))
            completion, env, trace = run_cpython(prefix, mask, initial=profiles[mask])
            assert completion == 'normal' and 'x' not in env
            if n == 7:
                assert [event[2] for event in trace if event[0] == 'return'] == [*range(1, 10), None], trace
                assert trace[-1] == ('return', 10, None) and len(trace) == 20, trace
            else:
                assert not trace
            expected[tag] = n == 7
    rows = rows_for(cases)
    for tag, row in rows.items():
        match_projection(row, None)
        if expected[tag]:
            assert lists(row) == [list(range(1, 10))] * 2 and [call[0] for call in row['calls']] == ['f'], (tag, row)
            assert 'closedGenerator' in row['heap'][-3] and row['globals']['x'] is None, (tag, row)
        else:
            assert not lists(row) and not row['calls'], (tag, row)
    print(f'{len(rows)} actual-mask comparisons of unchanged pinned legal prefixes passed')
    return rows


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path)
    args = parser.parse_args()
    controls()
    if args.corpus:
        pinned(args.corpus)
