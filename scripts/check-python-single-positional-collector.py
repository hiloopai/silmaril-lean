#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare a reached single-*args publication and its checked scalar helper actual."""

import argparse
import hashlib
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
GEN = runpy.run_path(str(ROOT / 'scripts/check-python-generator-comprehension.py'))
PIN = ('tests/python/programs/original/lambda-py/python-reference/functions/varargs.py',
       'c876edd961475ba8645cc1be7294bd04525034530cd6e94a17bad9243735849a')

LEAN = GEN['R']['SUPPLEMENTAL'].split('private def result')[0] + r'''
private def describe (get : String → Option Core.Closure.Value) (name : String) : Json :=
  match get name with
  | some (.function fn) => toJson fn.code.key
  | some value => toJson (reprStr value)
  | none => Json.null
private def cells (heap : Core.Closure.Heap) : Json :=
  toJson ((List.range heap.next).map (fun n => (heap.contents n).map reprStr))
private def bindings (get : String → Option Core.Closure.Value) : Json :=
  Json.mkObj (["f", "saved", "tail"].map (fun name => (name, describe get name)))
private def view {scope : Source.Scope} : List Core.Closure.Executor.Event × State scope → Json
  | (events, .finished session completion) =>
    let enters := events.filterMap fun | .enter (.function fn) => some fn.code.key | _ => none
    Json.mkObj [("completion", toJson (reprStr completion)), ("heap", cells session.heap),
      ("globals", bindings session.globals), ("entries", toJson enters)]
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
      else if mask == "supplied" then ⟨[], [("___assertEqual", .helper .assertEqual)]⟩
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
    let reached := if captured then Seeded.runWithFrameBuiltins space compiled heap ⟨object.address⟩
      else Seeded.run space compiled heap
    return Json.mkObj [("ordinary", view (runPrefix compiled.table 512 start)),
      ("finite", view (runPrefixFinite rows 512 start)), ("seeded", toJson (reprStr reached.completion)),
      ("heap", cells reached.heap), ("globals", bindings (Seeded.generatorGlobals reached.residual { context with heap := reached.heap })),
      ("receipts", toJson (reached.calls.map (fun call => (call.callee, reprStr call.observation.result))))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''


def rows_for(cases):
    snippets = [GEN['snippet'](n, tag, mask, text) for n, (tag, mask, text) in enumerate(cases)]
    result = {}
    for i in range(0, len(snippets), 14):
        result.update(GEN['R']['run_batch'](ROOT, GEN['R']['PREAMBLE'] + LEAN, snippets[i:i + 14]))
    return result


def oracle(text, initial, helper):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(text, '<collector>', 'exec', dont_inherit=True)
    entries, helper_entries = [], []

    def trace(frame, event, _):
        if frame.f_code.co_filename == code.co_filename:
            assert frame.f_builtins is env['__builtins__']
            if event == 'call' and frame.f_code is not code:
                entries.append((frame.f_code.co_name, tuple(frame.f_locals.values())[0]))
        if event == 'call' and frame.f_code is helper.__code__:
            helper_entries.append(tuple(frame.f_locals.values()))
        return trace

    error = None
    try:
        sys.settrace(trace)
        exec(code, env)
    except Exception as failure:
        error = failure
    finally:
        sys.settrace(None)
    return env, error, entries, helper_entries


def parity(row, entries, receipt_names, fault=None):
    ordinary = row['ordinary']
    assert ordinary == row['finite'], row
    assert ordinary['heap'] == row['heap'] and ordinary['globals'] == row['globals'], row
    assert ordinary['entries'] == entries, row
    assert [receipt[0] for receipt in row['receipts']] == receipt_names, row
    if fault:
        expected, projected = fault if isinstance(fault, tuple) else (fault, fault)
        assert expected in ordinary['completion'] and projected in row['seeded'], row
    else:
        assert row['seeded'] == 'Except.ok ()' and ordinary['completion'].endswith('.normal'), row


def packed(row):
    return [[int(value) for value in re.findall(r'\.Value\.int \(?(-?\d+)', cell)]
            for cell in row['heap'] if cell and '.Value.tuple\n' in cell]


def controls():
    def helper(left, right):
        assert left == right, (left, right)

    supplied = {'__builtins__': {'___assertEqual': helper}}
    captured = {'__builtins__': {'__name__': 'builtins', '__build_class__': __build_class__}, '__name__': '__main__'}
    normal = 'f = lambda *a: 17\n___assertEqual(f(3, -1), 17)\n'
    alias = ('def f(*a):\n    return 11\nsaved = f\nf = lambda *a: 22\n'
             '___assertEqual(saved(9, 8, 7), 11)\n___assertEqual(f(), 22)\n')
    cases = [('different_literals', 'supplied', supplied, normal),
             ('rebound_alias', 'stock_preamble', dict(captured, ___assertEqual=helper), alias),
             ('captured_no_fallback', 'stock_builtin', captured, normal),
             ('outer_noncallable', 'stock_preamble', dict(captured, ___assertEqual=helper),
              normal.replace('___assertEqual(f', '___assertEqual = 4\n___assertEqual(f')),
             ('helper_fault', 'supplied', supplied, normal.replace(', 17)\n', ', 18)\n')),
             ('mixed_signature', 'supplied', supplied, 'f = lambda *a, b: 17\n'),
             ('mapping_collector', 'supplied', supplied, 'f = lambda **a: 17\n')]
    rows = rows_for((tag, mask, text) for tag, mask, _, text in cases)
    for tag, _, ns, text in cases:
        env, error, entries, helpers = oracle(text, ns, helper)
        row = rows[tag]
        if tag in ('mixed_signature', 'mapping_collector'):
            assert error is None and entries == helpers == [] and 'parameterProfile' in row['compiler'], row
        elif tag == 'captured_no_fallback':
            assert type(error) is NameError and error.name == '___assertEqual' and entries == helpers == []
            parity(row, [], [], 'nameError "___assertEqual"')
            assert not packed(row)
        elif tag == 'rebound_alias':
            assert error is None and env['saved'] is not env['f']
            assert entries == [('f', (9, 8, 7)), ('<lambda>', ())] and helpers == [(11, 11), (22, 22)]
            parity(row, [0, 1], ['saved', '___assertEqual', 'f', '___assertEqual'])
            assert row['globals']['saved'] == 0 and row['globals']['f'] == 1 and packed(row) == [[9, 8, 7]]
        else:
            assert entries == [('<lambda>', (3, -1))], (tag, error, entries)
            assert packed(row) == [[3, -1]], row
            if tag == 'different_literals':
                assert error is None and helpers == [(17, 17)]
                parity(row, [0], ['f', '___assertEqual'])
            elif tag == 'helper_fault':
                assert type(error) is AssertionError and error.args == ((17, 18),) and helpers == [(17, 18)]
                parity(row, [0], ['f', '___assertEqual'], ('unequalIntegers', 'integerPair'))
            else:
                assert type(error) is TypeError and not helpers
                parity(row, [0], ['f', '___assertEqual'], 'notCallable')
    print(f'{len(rows)} separate single-collector controls passed')


def pinned(corpus):
    path, sha = PIN
    raw = (corpus / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == sha
    get_helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers']
    legacy = get_helpers(corpus)
    extra = get_helpers(corpus, names=('___assertTrue', '___assertFalse', '___assertIs', '___assertIsNot',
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
    cases, observed = [], {}
    for n in range(1, len(raw.splitlines()) + 1):
        prefix = b''.join(raw.splitlines(keepends=True)[:n]).decode()
        try:
            compile(prefix, path, 'exec', dont_inherit=True)
        except SyntaxError:
            continue
        for mask, initial in profiles.items():
            tag = f'{n}:{mask}'
            cases.append((tag, mask, prefix))
            observed[tag] = oracle(prefix, initial, legacy['___assertEqual'])
    rows = rows_for(cases)
    assert len(rows) == 56
    for tag, row in rows.items():
        n, mask = tag.split(':')
        line = int(n)
        env, error, entries, helpers = observed[tag]
        missing = line >= 4 and mask in ('true_empty', 'stock_builtin', 'stock_helpers_builtin')
        reached = sum(line >= step for step in (4, 5, 8, 9)) if not missing else 0
        expected = [('f', ()), ('f', (1, 2, 3)), ('<lambda>', ()), ('<lambda>', (4, 5, 6))][:reached]
        assert entries == expected and helpers == [(0, 0)] * reached, (tag, entries, helpers)
        if missing:
            assert type(error) is NameError and error.name == '___assertEqual' and env['f'].__name__ == 'f'
        else:
            assert error is None
            if line >= 7:
                assert env['f'].__name__ == '<lambda>'
        parity(row, [0, 0, 1, 1][:reached], ['f', '___assertEqual'] * reached,
               'nameError "___assertEqual"' if missing else None)
        assert row['globals']['f'] == (1 if line >= 7 and not missing else 0 if line >= 3 else None), (tag, row)
        assert packed(row) == [list(values) for _, values in entries if values], (tag, row)
    print(f'{len(rows)} actual-mask single-collector observations on unchanged legal prefixes passed')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path)
    args = parser.parse_args()
    controls()
    if args.corpus:
        pinned(args.corpus)
