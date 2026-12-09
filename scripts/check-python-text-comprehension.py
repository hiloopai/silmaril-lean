#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the text append loop and ordered identity comprehension in CPython 3.13.5."""

import argparse
import ast
import dis
import hashlib
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
GEN = runpy.run_path(str(ROOT / 'scripts/check-python-generator-comprehension.py'))
PIN = ('tests/python/programs/original/lambda-py/python-reference/scope/test-builtin-scope-iter.py',
       '543b34b0b70bf28a921d25aa71b31b8dc0e463e9b446940e9b514126481f0310')

LEAN = GEN['R']['SUPPLEMENTAL'].split('private def result')[0] + r'''
private def viewBindings (get : String → Option Core.Closure.Value) : Json :=
  Json.mkObj (["list", "xs", "str", "item", "iter", "next", "tail", "it", "alias", "first"].map
    (fun name => (name, toJson ((get name).map reprStr))))
private def viewCells (heap : Core.Closure.Heap) : Json :=
  toJson ((List.range heap.next).map (fun n => (heap.contents n).map reprStr))
private def viewState {scope : Source.Scope} : State scope → Json
  | .finished session completion => Json.mkObj [("completion", toJson (reprStr completion)),
    ("heap", viewCells session.heap), ("globals", viewBindings session.globals)]
  | _ => toJson ("not finished" : String)
private def observe (tag mask : String) (source : Source.Module) : IO Unit := do
  let data := match compile source with
  | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
  | .ok compiled => Id.run do
    let placement := if mask.endsWith "preamble" then Seeded.SeedPlacement.preamble else .builtin
    let space : Namespace :=
      if mask.startsWith "stock_helpers" then withHelpers placement
      else if mask.startsWith "stock" then stock placement
      else if mask.startsWith "legacy" then Seeded.legacySeed placement
      else if mask == "supplied" then ⟨[("iter", .builtin (.iterator .iter)),
        ("next", .builtin (.iterator .next)), ("___assertEqual", .helper .assertEqual)], []⟩
      else .empty
    let captured := mask.startsWith "stock"
    let key name : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)
    let (object, heap) := if captured then Core.Closure.Heap.empty.allocate (.namespaceDictionaryData
      [(key "__name__", .atom (.text (Core.Text.ofString "builtins"))), (key "__build_class__", .buildClass)])
      else (⟨0⟩, Core.Closure.Heap.empty)
    let owner := if captured then some ⟨object.address⟩ else none
    let context : Seeded.CallContext := { heap, table := compiled.table, fuel := 1000, frameBuiltins := owner }
    let session := { (Seeded.callbackSession space heap) with globals := Seeded.generatorGlobals space context }
    let start := State.ready session compiled.instructions
    let rows := compiled.entries.zipIdx.foldl
      (fun (rows : Core.Closure.Finite.Executor.CodeRows) (entry, key) => rows.insert key entry) ∅
    let ordinary := viewState (runPrefix compiled.table 4096 start).2
    let finite := viewState (runPrefixFinite rows 4096 start).2
    let result := if captured then Seeded.runWithFrameBuiltins space compiled heap ⟨object.address⟩
      else Seeded.run space compiled heap
    return Json.mkObj [("ordinary", ordinary), ("finite", finite),
      ("seeded", toJson (reprStr result.completion)), ("heap", viewCells result.heap),
      ("globals", viewBindings (Seeded.generatorGlobals result.residual { context with heap := result.heap })),
      ("receipts", toJson (result.calls.map (fun call => (call.callee, reprStr call.observation.result))))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''


def seeded_rows(cases):
    snippets = [GEN['snippet'](n, tag, mask, text) for n, (tag, mask, text) in enumerate(cases)]
    result = {}
    for i in range(0, len(snippets), 12):
        result.update(GEN['R']['run_batch'](ROOT, GEN['R']['PREAMBLE'] + LEAN, snippets[i:i + 12]))
    return result


def capture():
    return {'__name__': 'builtins', '__build_class__': __build_class__}


def oracle(text, initial, helper):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(text, '<text-loop>', 'exec', dont_inherit=True)
    ops = {op.offset: op.opname for op in dis.get_instructions(code)}
    events, args = [], []

    def trace(frame, event, value):
        if frame.f_code is code:
            assert frame.f_builtins is env['__builtins__']
            frame.f_trace_opcodes = True
            if event == 'opcode' and ops[frame.f_lasti] in ('GET_ITER', 'FOR_ITER', 'LIST_APPEND'):
                events.append((frame.f_lineno, ops[frame.f_lasti]))
        if event == 'call' and helper and frame.f_code is helper.__code__:
            args.append(tuple(frame.f_locals.values()))
        return trace

    error = None
    try:
        sys.settrace(trace)
        exec(code, env)
    except Exception as failure:
        error = failure
    finally:
        sys.settrace(None)
    return env, error, events, args


def lists(row):
    return [[int(point) for point in re.findall(r'points := \[(\d+)\]', cell)] for cell in row['heap']
            if cell and re.match(r'[^\n]*\.Value\.flatList(?:Data)?\s', cell)]


def cursors(row):
    return [cell for cell in row['heap'] if cell and '.Value.liveIteratorData' in cell]


def parity(row, fault):
    assert row['ordinary'] == row['finite'], row
    assert row['heap'] == row['ordinary']['heap'] and row['globals'] == row['ordinary']['globals'], row
    if fault:
        projected = 'ModuleFailure.unsupported' if fault == 'unsupportedPreparedCall' else fault
        assert projected in row['seeded'] and fault in row['ordinary']['completion'], row
    else:
        assert row['seeded'] == 'Except.ok ()' and row['ordinary']['completion'].endswith('.normal'), row


def controls():
    def helper(left, right):
        assert left == right, (left, right)

    supplied = {'__builtins__': dict(iter=iter, next=next, ___assertEqual=helper)}
    stock = {'__builtins__': capture(), '__name__': '__main__'}
    empty = {'__builtins__': {}}
    cases = {
        'unicode': ('supplied', supplied, r"""
str = 'é😀\ud800e\u0301\x00'
xs = []
alias = xs
next = 0
for iter in str:
    alias.append(iter)
item = 5
___assertEqual(xs, [item for item in str])
""", None, None, [[233, 128512, 55296, 101, 769, 0]] * 2, 2, ['___assertEqual']),
        'active_alias': ('supplied', supplied, """
str = 'abc'
it = iter(str)
alias = it
first = next(it)
xs = []
for item in alias:
    xs.append(item)
___assertEqual(xs, [item for item in alias])
""", AssertionError, 'assertionListPair', [[98, 99], []], 1,
                         ['iter', 'next', '___assertEqual']),
        'active_rhs': ('supplied', supplied, """
str = 'abc'
it = iter(str)
alias = it
first = next(it)
xs = []
empty = ''
for item in empty:
    xs.append(item)
___assertEqual(xs, [item for item in alias])
""",
                       AssertionError, 'assertionListPair', [[], [98, 99]], 2, ['iter', 'next', '___assertEqual']),
        'empty': ('supplied', supplied, "str = ''\nxs = []\nitem = 7\nfor item in str:\n    xs.append(item)\n"
                  '___assertEqual(xs, [item for item in str])\n', None, None, [[], []], 2, ['___assertEqual']),
        'missing_helper': ('stock_builtin', stock, '___assertEqual(absent, [item for item in missing])\n',
                           NameError, 'nameError "___assertEqual"', [], 0, []),
        'missing_left': ('supplied', supplied, '___assertEqual(absent, [item for item in missing])\n',
                         NameError, 'nameError "absent"', [], 0, []),
        'missing_right': ('supplied', supplied, 'xs = []\n___assertEqual(xs, [item for item in missing])\n',
                          NameError, 'nameError "missing"', [[]], 0, []),
        'shadowed_callee': ('stock_preamble', dict(stock, ___assertEqual=helper),
                            "___assertEqual = 0\nxs = []\nstr = 'é'\n___assertEqual(xs, [item for item in str])\n",
                            TypeError, 'typeError', [[], [233]], 1, []),
        'noniterable_before_call': ('supplied', supplied,
                                    '___assertEqual = 0\nxs = []\nstr = 1\n___assertEqual(xs, [item for item in str])\n',
                                    TypeError, 'typeError', [[]], 0, []),
        'no_receiver_before_pull': ('true_empty', empty, "str = ''\nfor item in str:\n    missing.append(item)\n",
                                    None, None, [], 1, []),
        'missing_receiver': ('true_empty', empty, "str = 'ab'\nfor item in str:\n    missing.append(item)\n",
                             NameError, 'nameError "missing"', [], 1, []),
        'receiver_rebound_by_target': ('true_empty', empty, "str = 'ab'\nitem = []\nfor item in str:\n    item.append(item)\n",
                                       AttributeError, 'attributeError', [[]], 1, []),
        'exact_budget': ('supplied', supplied, f"str = '{'a' * 128}'\nxs = []\nfor iter in str:\n    xs.append(iter)\n"
                         '___assertEqual(xs, [item for item in str])\n',
                         None, None, [[97] * 128] * 2, 2, ['___assertEqual']),
        'cutoff': ('supplied', supplied, f"str = '{'a' * 130}'\nxs = []\n___assertEqual(xs, [item for item in str])\n",
                   AssertionError, 'unsupportedPreparedCall', [[], [97] * 129], 1, []),
    }
    prepared = [(tag, mask, source.lstrip() + 'tail = 9\n')
                for tag, (mask, _, source, *_) in cases.items()]
    rows = seeded_rows(prepared)
    for tag, _, source in prepared:
        _, initial, _, failure, fault, expected, count, receipts = cases[tag]
        env, error, events, args = oracle(source, initial, helper)
        assert type(error) is (failure or type(None)), (tag, error)
        if tag == 'noniterable_before_call':
            assert str(error) == "'int' object is not iterable"
        if tag == 'shadowed_callee':
            assert str(error) == "'int' object is not callable"
        row = rows[tag]
        parity(row, fault)
        assert lists(row) == expected and len(cursors(row)) == count, (tag, row)
        assert [r[0] for r in row['receipts']] == receipts, (tag, row)
        assert (row['globals']['tail'] is None) == (fault is not None), (tag, row)
        if tag in ('missing_receiver', 'receiver_rebound_by_target', 'cutoff'):
            assert 'LiveIteratorCursor.text' in cursors(row)[0], (tag, row)
        else:
            assert all('LiveIteratorCursor.exhausted' in cell for cell in cursors(row)), (tag, row)
        if tag == 'unicode':
            assert args[0][0] is env['alias'] and args[0][0] is not args[0][1]
            assert row['globals']['alias'] == row['globals']['xs']
            assert row['globals']['item'].endswith('Value.int 5')
            assert row['globals']['next'].endswith('Value.int 0')
        if tag.startswith('active_'):
            assert env['alias'] is env['it'] and row['globals']['alias'] == row['globals']['it']
            assert row['globals']['first'] and 'points := [97]' in row['globals']['first']
        if tag in ('missing_receiver', 'receiver_rebound_by_target'):
            assert env['item'] == 'a' and 'points := [97]' in row['globals']['item']
            assert 'points := [98]' in cursors(row)[0]
        if tag == 'cutoff':
            assert len(args[0][1]) == 130 and 'points := [97]' in cursors(row)[0]
    print(f'{len(rows)} separate text comprehension controls passed')


def pinned(corpus):
    path, sha = PIN
    raw = (corpus / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers']
    legacy = helpers(corpus)
    extra = helpers(corpus, names=('___assertTrue', '___assertFalse', '___assertIs', '___assertIsNot',
                                  '___assertIn', '___assertNotIn', '___assertFail'))
    profiles = {
        'true_empty': {'__builtins__': {}},
        'legacy_builtin': {'__builtins__': dict(legacy, AssertionError=AssertionError)},
        'legacy_preamble': {'__builtins__': {'AssertionError': AssertionError}, **legacy},
        'stock_builtin': {'__builtins__': capture(), '__name__': '__main__'},
        'stock_preamble': {'__builtins__': capture(), '__name__': '__main__', **legacy},
        'stock_helpers_builtin': {'__builtins__': capture(), '__name__': '__main__'},
        'stock_helpers_preamble': {'__builtins__': capture(), '__name__': '__main__', **legacy, **extra},
    }
    cases, observed = [], {}
    for n in range(1, len(raw.splitlines()) + 1):
        text = b''.join(raw.splitlines(keepends=True)[:n]).decode()
        try:
            compile(text, path, 'exec', dont_inherit=True)
        except SyntaxError:
            continue
        for mask, initial in profiles.items():
            tag = f'{n}:{mask}'
            cases.append((tag, mask, text))
            observed[tag] = oracle(text, initial, legacy['___assertEqual'])
    rows = seeded_rows(cases)
    assert len(rows) == 28
    for tag, row in rows.items():
        env, error, events, args = observed[tag]
        n, mask = tag.split(':')
        missing = n == '5' and mask in ('true_empty', 'stock_builtin', 'stock_helpers_builtin')
        assert type(error) is (NameError if missing else type(None)), (tag, error)
        parity(row, 'nameError "___assertEqual"' if missing else None)
        if n in ('4', '5'):
            assert env['list'] == list(env['str']) and env['iter'] == 'n'
            assert row['globals']['iter'] and 'points := [110]' in row['globals']['iter']
            assert events.count((3, 'GET_ITER')) == 1 and events.count((3, 'FOR_ITER')) == 68, (tag, events)
        expected = [[ord(c) for c in env['list']]] if 'list' in env else []
        reached = n == '5' and not missing
        if reached:
            assert len(args) == 1 and args[0][0] is env['list'] and args[0][0] is not args[0][1]
            assert events.count((5, 'GET_ITER')) == 2  # CPython re-acquires the same iterator.
            assert events.count((5, 'FOR_ITER')) == 68 and events.count((5, 'LIST_APPEND')) == 67
            expected.append([ord(c) for c in args[0][1]])
        else:
            assert not args and all(line != 5 for line, _ in events)
        assert lists(row) == expected, (tag, row)
        assert len(cursors(row)) == int(n in ('4', '5')) + int(reached), (tag, row)
        assert all('LiveIteratorCursor.exhausted' in cell for cell in cursors(row)), (tag, row)
        assert [r[0] for r in row['receipts']] == (['___assertEqual'] if reached else []), (tag, row)
    print(f'{len(rows)} actual-mask comparisons on unchanged legal prefixes passed')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path)
    args = parser.parse_args()
    controls()
    if args.corpus:
        pinned(args.corpus)
