#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Trace the exact fixed-plus-mapping collector, including returned tuple identity."""

import argparse
import hashlib
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
DIRECT = runpy.run_path(str(ROOT / 'scripts/check-python-direct-keyword-collector.py'))
GEN = DIRECT['GEN']
PIN = DIRECT['PIN']

LEAN = GEN['R']['SUPPLEMENTAL'].split('private def result')[0] + r'''
private def tupleView (items : List Core.Module.TupleDispatch.Element) (extra : List (String × Json)) : Json :=
  let fields := ("flat", toJson (items.map reprStr)) :: extra
  if items.any (fun | .intTuple .. => true | _ => false) then
    Json.mkObj (fields ++ [("nested", toJson (items.map fun
      | .intTuple addr tail => Json.mkObj [("address", toJson addr), ("tail", toJson tail)]
      | .int value => toJson value
      | other => toJson (reprStr other)))])
  else Json.mkObj fields

private def describe (heap : Core.Closure.Heap) : Core.Closure.Value → Json
  | .int n => toJson n
  | .dictionary object => Json.mkObj [("dict", toJson object.address)]
  | .tuple items => tupleView items []
  | .tupleObject object => tupleView object.contents [("address", toJson object.address)]
  | .collectedTuple object => Json.mkObj [("tuple", toJson object.identity.address),
      ("values", toJson ((Core.Closure.Dispatch.readCollectedTuple heap object).map (·.map fun
        | .int n => toJson n
        | .dictionary entry => Json.mkObj [("dict", toJson entry.address)]
        | .tuple items => Json.mkObj [("flat", toJson (items.map reprStr))]
        | .tupleObject entry => Json.mkObj [("flat", toJson (entry.contents.map reprStr)),
            ("address", toJson entry.address)]
        | other => toJson (reprStr other))))]
  | .function fn => Json.mkObj [("code", toJson fn.code.key)]
  | value => toJson (reprStr value)
private def bindings (heap : Core.Closure.Heap) (get : String → Option Core.Closure.Value) : Json :=
  Json.mkObj (["f", "g", "t1", "t2", "t3", "t4", "t5", "t6", "result", "tailref", "alias", "dictref", "old", "current", "d", "e"].map fun name =>
    (name, (get name).elim Json.null (describe heap)))
private def atom : Core.Module.Dictionary.Atom → Json
  | .text value => toJson (String.ofList (value.points.map (Char.ofNat ∘ UInt32.toNat)))
  | .scalar (.int n) => toJson n
  | .scalar (.bool b) => toJson b
  | .scalar .none => Json.null
  | other => toJson (reprStr other)
private def cells (heap : Core.Closure.Heap) : Json :=
  toJson ((List.range heap.next).map fun n =>
    match heap.dictionaryEntries? ⟨n⟩ with
    | some entries => toJson (entries.map fun (key, value) => [atom key, atom value])
    | none => (heap.contents n).elim Json.null (describe heap))
private def view {scope : Source.Scope} : List Core.Closure.Executor.Event × State scope → Json
  | (events, .finished session completion) =>
    let entries := events.filterMap fun | .enter (.function fn) => some fn.code.key | _ => none
    Json.mkObj [("completion", toJson (reprStr completion)), ("entries", toJson entries),
      ("heap", cells session.heap), ("globals", bindings session.heap session.globals)]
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
      ("heap", cells reached.heap), ("globals", bindings reached.heap
        (Seeded.generatorGlobals reached.residual { context with heap := reached.heap })),
      ("receipts", toJson (reached.calls.map (fun call => (call.callee, reprStr call.observation.result))))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''


def rows_for(cases):
    snippets = [GEN['snippet'](n, tag, mask, text) for n, (tag, mask, text) in enumerate(cases)]
    return {key: value for i in range(0, len(snippets), 14)
            for key, value in GEN['R']['run_batch'](ROOT, GEN['R']['PREAMBLE'] + LEAN, snippets[i:i + 14]).items()}


def match_type_error(row, error):
    for completion in (row['ordinary']['completion'], row['seeded']):
        assert 'ExceptionClass.typeError' in completion, row
        points = re.search(r'points := \[([\d,\s]+)\]', completion)[1]
        assert ''.join(chr(int(point)) for point in points.split(',')) == str(error), (error, row)


def tuple_ref(row, name, values, entries):
    bound = row['globals'][name]
    obj = bound['values'][-1]
    assert bound['values'] == [*values, obj] and row['heap'][bound['tuple']] == bound, row
    assert row['heap'][obj['dict']] == entries and obj['dict'] < bound['tuple'], row
    return obj


def controls():
    def helper(left, right):
        assert left == right

    supplied = {'__builtins__': {'___assertEqual': helper}}
    frame = {'__name__': 'builtins', '__build_class__': __build_class__}
    default = 'def f(a,b=2,**kw):\n    return (a,b,kw)\n'
    cases = [
        ('default_order_alias', 'supplied', supplied, default + 'result = f(11,z=3,a2=1)\nalias = result\n'
         'dictref = alias[2]\n___assertEqual(alias[2], {"a2":1,"z":3})\n'),
        ('retained_default', 'supplied', supplied, default + 'alias = f\n' + default.replace('b=2','b=8')
         + 'old = alias(a=5)\ncurrent = f(7)\n'),
        ('duplicate', 'supplied', supplied, default + 'result = f(1,a=2,z=4)\n'),
        ('duplicate_before_arity', 'supplied', supplied, default + 'result = f(1,2,3,a=4)\n'),
        ('missing', 'supplied', supplied, default + 'result = f(z=3)\n'),
        ('arity', 'supplied', supplied, default + 'result = f(1,2,3)\n'),
        ('first_actual', 'supplied', supplied, default + 'result = f(first,a=second,z=third)\n'),
        ('second_actual', 'supplied', supplied, default + 'result = f(1,a=second,z=third)\n'),
        ('captured_helper', 'stock_builtin', {'__builtins__': frame, '__name__': '__main__'},
         default + 'result = f(1,y=2)\n___assertEqual(result[999], {})\n'),
        ('live_index', 'stock_preamble', {'__builtins__': frame, '__name__': '__main__', '___assertEqual': helper},
         default + 'result = f(1,y=2)\n___assertEqual(result[999], {})\n'),
        ('shadowed_helper', 'stock_preamble', {'__builtins__': frame, '__name__': '__main__', '___assertEqual': helper},
         default + 'result = f(1,y=2)\n___assertEqual = 7\n___assertEqual(result[2], {})\n'),
        ('callback_spread_refuses', 'supplied', supplied, default + 'def mapping():\n    return {"x":3}\n'
         'result = f(1,**mapping())\n'),
        ('keyword_only_refuses', 'supplied', supplied,
         'def f(a,*b,c,**kw):\n    return (a,b,c,kw)\n'),
    ]
    rows = rows_for((tag, mask, text) for tag, mask, _, text in cases)
    parity = DIRECT['COLLECTOR']['parity']
    for tag, _, space, text in cases:
        env, err, _, entries, calls = DIRECT['oracle'](text, space, helper)
        row = rows[tag]
        if tag == 'default_order_alias':
            assert err is None and env['dictref'] is env['result'][2] is env['alias'][2] is entries[0]['kw']
            assert list(env['dictref'].items()) == [('z',3), ('a2',1)]
            parity(row, [0], ['f', '___assertEqual'])
            target = tuple_ref(row, 'result', [11,2], [['z',3],['a2',1]])
            assert row['globals']['dictref'] == target and row['globals']['alias'] == row['globals']['result']
        elif tag == 'retained_default':
            assert err is None and env['old'][:2] == (5,2) and env['current'][:2] == (7,8)
            assert env['old'][2] is not env['current'][2]
            parity(row, [0,1], ['alias','f'])
            assert tuple_ref(row, 'old', [5,2], []) != tuple_ref(row, 'current', [7,8], [])
        elif tag in ('duplicate','duplicate_before_arity','missing','arity'):
            assert type(err) is TypeError and not (entries or calls) and 'result' not in env
            parity(row, [], [], 'ExceptionClass.typeError')
            match_type_error(row, err)
            assert row['heap'] == [] and row['globals']['result'] is None
        elif tag in ('first_actual','second_actual'):
            name = tag.split('_')[0]
            assert type(err) is NameError and err.name == name and not (entries or calls)
            parity(row, [], [], f'nameError "{name}"')
            assert row['heap'] == []
        elif tag == 'shadowed_helper':
            assert type(err) is TypeError and len(entries) == 1 and not calls
            parity(row, [0], ['f'], 'ExceptionClass.typeError')
            match_type_error(row, err)
            rhs = row['heap'][-1]
            assert rhs == [] and len(row['heap']) == 4
        elif tag in ('captured_helper','live_index'):
            fault = 'nameError "___assertEqual"' if tag == 'captured_helper' else 'ExceptionClass.indexError'
            assert type(err) is (NameError if tag == 'captured_helper' else IndexError) and len(entries) == 1 and not calls
            parity(row, [0], ['f'], fault)
            tuple_ref(row, 'result', [1,2], [['y',2]])
            assert len(row['heap']) == 3   # Existing frame, kwargs dict, returned tuple; no RHS.
        else:
            assert err is None and 'compiler' in row, row
    print(f'{len(rows)} separate fixed keyword collector controls passed')


def namespaces(corpus):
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
    return profiles, legacy['___assertEqual']


def pinned(corpus):
    path, digest = PIN
    raw = (corpus / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == digest
    profiles, helper = namespaces(corpus)
    cases = [(f'{n}:{mask}', mask, b''.join(raw.splitlines(keepends=True)[:n]).decode())
             for n in (*range(1, 5), *range(6, 13)) for mask in profiles]
    rows = rows_for(cases)
    parity = DIRECT['COLLECTOR']['parity']
    for tag, mask, text in cases:
        env, fault, _, actual_entries, actual_calls = DIRECT['oracle'](text, profiles[mask], helper)
        n = int(tag.split(':')[0])
        row = rows[tag]
        missing = n >= 2 and mask in ('true_empty','stock_builtin','stock_helpers_builtin')
        if missing:
            assert type(fault) is NameError and fault.name == '___assertEqual' and not (actual_entries or actual_calls)
            parity(row, [], [], 'nameError "___assertEqual"')
            assert len(row['heap']) == int(mask.startswith('stock')) and row['globals']['f'] is None
        else:
            assert fault is None
            entries = [0] if n >= 2 else []
            calls = ['<lambda>', '___assertEqual'] if entries else []
            if n >= 8:
                entries.append(1)
                calls += ['f'] + ['___assertEqual'] * min(3, n-8)
                assert env['t1'] == (11,22,{}) and env['t1'][2] is actual_entries[-1]['kwargs']
                assert list(env['t1'][2]) == []
                tuple_ref(row, 't1', [11,22], [])
            parity(row, entries, calls)
            assert len(actual_entries) == len(entries)
            assert len(actual_calls) == calls.count('___assertEqual')
            assert row['globals']['f'] == ({'code':1} if n >= 6 else None), row
    print(f'{len(rows)} actual-mask observations on unchanged legal prefixes before expansion passed '
          '(per runner: 47 normals, 30 delivered NameErrors; 28 and 21 newly reached, respectively)')



if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3,13,5)
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--corpus', type=Path)
    parsed = args.parse_args()
    controls()
    if parsed.corpus:
        pinned(parsed.corpus)
