#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare ordered, fresh kwargs dictionaries from directly called lambdas."""

import argparse
import hashlib
from pathlib import Path
import runpy
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
COLLECTOR = runpy.run_path(str(ROOT / 'scripts/check-python-single-positional-collector.py'))
GEN = COLLECTOR['GEN']
PIN = ('tests/python/programs/original/lambda-py/python-reference/functions/kwarg.py',
       'd26df1da55022292e667dd8018a7aca52aca9c88e37a6729bc93aa2888e12304')

LEAN = GEN['R']['SUPPLEMENTAL'].split('private def result')[0] + r'''
private def textKey : Core.Module.Dictionary.Atom → Json
  | .text value => toJson (String.ofList (value.points.map (Char.ofNat ∘ UInt32.toNat)))
  | other => toJson (reprStr other)
private def atomValue : Core.Module.Dictionary.Atom → Json
  | .scalar (.int n) => toJson n
  | .scalar (.bool b) => toJson b
  | other => toJson (reprStr other)
private def cells (heap : Core.Closure.Heap) : Json :=
  toJson ((List.range heap.next).map fun n =>
    match heap.dictionaryEntries? ⟨n⟩ with
    | some entries => toJson (entries.map fun (key, value) => [textKey key, atomValue value])
    | none => Json.null)
private def bindings (get : String → Option Core.Closure.Value) : Json :=
  Json.mkObj (["bag", "saved", "other", "rest"].map fun name => (name, match get name with
    | some (.dictionary object) => toJson object.address
    | some (.int n) => toJson n
    | _ => Json.null))
private def view {scope : Source.Scope} : List Core.Closure.Executor.Event × State scope → Json
  | (events, .finished session completion) =>
    let entries := events.filterMap fun | .enter (.function fn) => some fn.code.key | _ => none
    Json.mkObj [("completion", toJson (reprStr completion)), ("entries", toJson entries),
      ("heap", cells session.heap), ("globals", bindings session.globals)]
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
    return GEN['R']['run_batch'](ROOT, GEN['R']['PREAMBLE'] + LEAN, snippets)


def oracle(text, initial, helper):
    # Observe construction by inspecting the actual module opcode stream,
    # without rewriting the pinned source or supplying any missing names.
    from dis import get_instructions

    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(text, '<mapping collector>', 'exec', dont_inherit=True)
    ops = {op.offset: op.opname for op in get_instructions(code)}
    created, entries, helper_calls = [], [], []

    def trace(frame, event, _):
        if frame.f_code.co_filename == code.co_filename:
            assert frame.f_builtins is env['__builtins__']
            if frame.f_code is code:
                frame.f_trace_opcodes = True
                if event == 'opcode' and ops.get(frame.f_lasti) == 'MAKE_FUNCTION':
                    created.append(frame.f_lineno)
            elif event == 'call':
                entries.append(dict(frame.f_locals))
        if event == 'call' and frame.f_code is helper.__code__:
            helper_calls.append(tuple(frame.f_locals.values()))
        return trace

    error = None
    try:
        sys.settrace(trace)
        exec(code, env)
    except Exception as failure:
        error = failure
    finally:
        sys.settrace(None)
    return env, error, created, entries, helper_calls


def parity(row, entries, receipts, dictionaries, offset=0, fault=None):
    COLLECTOR['parity'](row, entries, receipts, fault)
    assert row['heap'] == [None] * offset + dictionaries, row


def controls():
    def helper(first, second):
        assert first == second, (first, second)

    supplied = {'__builtins__': {'___assertEqual': helper}}
    frame = {'__name__': 'builtins', '__build_class__': __build_class__}
    captured = {'__builtins__': frame, '__name__': '__main__'}
    call = '___assertEqual((lambda **rest: rest)(z=3, a=1), {"a": 1, "z": 3})\n'
    failure_order = '___assertEqual((lambda **rest: rest)(z=first, a=second), {})\n'
    alias = ('rest = 7\nbag = (lambda **rest: rest)(z=rest, a=2)\nsaved = bag\n'
             'bag = (lambda **private: private)()\nother = (lambda **private: private)()\n')
    cases = [
        ('ordered', 'supplied', supplied, call),
        ('helper_alias', 'supplied', supplied, 'check = ___assertEqual\n___assertEqual = 4\n'
         + call.replace('___assertEqual', 'check')),
        ('captured_missing', 'stock_builtin', captured, failure_order),
        ('first_actual', 'supplied', supplied, failure_order),
        ('second_actual', 'supplied', supplied, 'first = 9\n' + failure_order),
        ('noncallable', 'supplied', supplied, '___assertEqual = 4\n' + call),
        ('alias', 'stock_builtin', captured, alias),
        ('mixed', 'supplied', supplied, 'bag = (lambda a, **rest: rest)(1)\n'),
        ('spread', 'supplied', supplied, 'bag = (lambda **rest: rest)(**{"z": 1})\n'),
    ]
    rows = rows_for((tag, mask, text) for tag, mask, _, text in cases)
    for tag, _, space, text in cases:
        env, error, created, entries, calls = oracle(text, space, helper)
        row = rows[tag]
        if tag in ('ordered', 'helper_alias'):
            assert error is None and len(created) == len(entries) == len(calls) == 1
            actual, expected = calls[0]
            assert actual is entries[0]['rest'] and actual is not expected
            assert list(actual) == ['z', 'a'] and list(expected) == ['a', 'z']
            name = 'check' if tag == 'helper_alias' else '___assertEqual'
            parity(row, [0], ['<lambda>', name], [[['z', 3], ['a', 1]], [['a', 1], ['z', 3]]])
        elif tag == 'captured_missing':
            assert type(error) is NameError and error.name == '___assertEqual' and not (created or entries or calls)
            parity(row, [], [], [], 1, 'nameError "___assertEqual"')
        elif tag in ('first_actual', 'second_actual'):
            name = tag.split('_')[0]
            assert type(error) is NameError and error.name == name and len(created) == 1 and not (entries or calls)
            parity(row, [], [], [], fault=f'nameError "{name}"')
        elif tag == 'noncallable':
            assert type(error) is TypeError and str(error) == "'int' object is not callable"
            assert len(created) == len(entries) == 1 and not calls
            parity(row, [0], ['<lambda>'], [[['z', 3], ['a', 1]], [['a', 1], ['z', 3]]],
                   fault='ExceptionClass.typeError')
            for completion in (row['ordinary']['completion'], row['seeded']):
                points = re.search(r'points := \[([\d,\s]+)\]', completion)[1]
                assert ''.join(chr(int(point)) for point in points.split(',')) == str(error)
        elif tag == 'alias':
            assert error is None and env['rest'] == 7 and len(created) == len(entries) == 3 and not calls
            assert env['saved'] is entries[0]['rest'] and list(env['saved'].items()) == [('z', 7), ('a', 2)]
            assert env['bag'] is entries[1]['private'] and env['other'] is entries[2]['private']
            assert env['bag'] == env['other'] == {} and env['bag'] is not env['other']
            parity(row, [0, 1, 2], ['<lambda>'] * 3, [[['z', 7], ['a', 2]], [], []], 1)
            assert [row['globals'][name] for name in ('saved', 'bag', 'other', 'rest')] == [1, 2, 3, 7], row
        else:
            assert error is None and len(entries) == 1 and 'compiler' in row, row
    print(f'{len(rows)} separate direct mapping-collector controls passed')


def pinned(corpus):
    path, digest = PIN
    raw = (corpus / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers']
    legacy = helpers(corpus)
    extra = helpers(corpus, names=('___assertTrue', '___assertFalse', '___assertIs', '___assertIsNot',
                                   '___assertIn', '___assertNotIn', '___assertFail'))
    frame = {'__name__': 'builtins', '__build_class__': __build_class__}
    profiles = {
        'true_empty': {'__builtins__': {}},
        'legacy_builtin': {'__builtins__': dict(legacy, AssertionError=AssertionError)},
        'legacy_preamble': {'__builtins__': {'AssertionError': AssertionError}, **legacy},
        'stock_builtin': {'__builtins__': frame, '__name__': '__main__'},
        'stock_preamble': {'__builtins__': frame, '__name__': '__main__', **legacy},
        'stock_helpers_builtin': {'__builtins__': frame, '__name__': '__main__'},
        'stock_helpers_preamble': {'__builtins__': frame, '__name__': '__main__', **legacy, **extra},
    }
    cases = [(f'{n}:{mask}', mask, b''.join(raw.splitlines(keepends=True)[:n]).decode())
             for n in range(1, 5) for mask in profiles]
    rows = rows_for(cases)
    for tag, mask, text in cases:
        _, error, created, entries, calls = oracle(text, profiles[mask], legacy['___assertEqual'])
        stock = int(mask.startswith('stock'))
        line = int(tag.split(':')[0])
        missing = mask in ('true_empty', 'stock_builtin', 'stock_helpers_builtin')
        if line == 1:
            assert error is None and not (created or entries or calls)
            parity(rows[tag], [], [], [], stock)
        elif missing:
            assert type(error) is NameError and error.name == '___assertEqual' and not (created or entries or calls)
            parity(rows[tag], [], [], [], stock, 'nameError "___assertEqual"')
        else:
            assert error is None and len(created) == len(entries) == len(calls) == 1
            actual, expected = calls[0]
            assert actual is entries[0]['kwarg'] and actual is not expected
            assert list(actual.items()) == list(expected.items()) == [('a', 1), ('b', 2)]
            parity(rows[tag], [0], ['<lambda>', '___assertEqual'], [[['a', 1], ['b', 2]]] * 2, stock)
    print(f'{len(rows)} actual-mask direct collector observations on unchanged legal prefixes passed')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path)
    args = parser.parse_args()
    controls()
    if args.corpus:
        pinned(args.corpus)
