#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare checked single-name deletion in module try suites with CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
PIN = 'original/k-python/programs/testtry15.py'
SHA256 = '82dca3a9a8c044fc6a66bf1f247ff49cffe1745a3fc37b14c9c1f096d264e023'
PREVIOUS = runpy.run_path(str(ROOT / 'scripts/check-python-captured-nullary-provider.py'))
REPLAY = PREVIOUS['R']
LEAN = REPLAY['PREAMBLE'] + REPLAY['SUPPLEMENTAL'].split('private def result', 1)[0] + r'''
private def ordinary {source : Source.Module} (c : Compiled source) (session : Core.Module.Functions.Session) : Json :=
  let (_, result) := runPrefix c.table 1024 (.ready session c.instructions)
  match result with
  | .finished reached status => Json.mkObj [
    ("completion", toJson (reprStr status)),
    ("globals", toJson (["before", "after", "e", "late", "marker"].map fun n => (n,
      (reached.globals n).bind fun | .int v => some v | _ => none))),
    ("caughtName", toJson ((reached.globals "e").isSome)),
    ("shadowsTypeError", toJson (reached.hasGlobal "TypeError")), ("cells", toJson reached.heap.next)]
  | _ => toJson ("step budget" : String)

private def checked {source : Source.Module} (c : Compiled source) (space : Namespace) (split : Bool) : Json :=
  let key s : Core.Module.Dictionary.Atom := .text (Core.Text.ofString s)
  let (object, heap) := if split then Core.Closure.Heap.empty.allocate
      (Core.Closure.namespaceDictionaryData [(key "__name__", .atom (.text (Core.Text.ofString "builtins"))),
        (key "__build_class__", .buildClass)]) else (⟨0⟩, Core.Closure.Heap.empty)
  let result := if split then Seeded.runWithFrameBuiltins space c heap ⟨object.address⟩ else Seeded.run space c heap
  let session := Seeded.moduleSession space { heap, table := c.table, fuel := 1024 }
  let globals := result.residual.moduleGlobals
  Json.mkObj [("completion", toJson (reprStr result.completion)),
    ("globals", toJson (["before", "after", "e", "late", "marker"].map fun n => (n,
      (Core.Module.SeededCall.lookupBinding globals n).bind fun | .int v => some v | _ => none))),
    ("caughtName", toJson ((Core.Module.SeededCall.lookupBinding globals "e").isSome)),
    ("shadowsTypeError", toJson ((Core.Module.SeededCall.lookupBinding globals "TypeError").isSome)),
    ("cells", toJson result.heap.next), ("calls", toJson (result.calls.map (·.callee))),
    ("sameProvider", toJson (result.residual.builtins == space.builtins)),
    ("ordinary", ordinary c session)]

private def audit (tag : String) (src : Source.Module) : IO Unit := do
  let data := match compile src with
  | .error e => Json.mkObj [("refused", toJson (reprStr e))]
  | .ok c => Json.mkObj ([
      ("checkedSuite", toJson (c.instructions.any fun | .exceptionalTry _ => true | _ => false)),
      ("checkedCalls", toJson (c.instructions.any fun | .tryCalls _ => true | _ => false)),
      ("true_empty", checked c .empty false),
      ("legacy_builtin", checked c (Seeded.legacySeed .builtin) false),
      ("legacy_preamble", checked c (Seeded.legacySeed .preamble) false)] ++
      ([false, true].flatMap fun helpers => [false, true].flatMap fun preamble =>
        let placement : Seeded.SeedPlacement := if preamble then .preamble else .builtin
        let profile := "stock" ++ (if helpers then "_helpers" else "") ++ (if preamble then "_preamble" else "_builtin")
        let space := if helpers then withHelpers placement else stock placement
        let focused : Namespace := { space with builtins :=
          [("__name__", .text (Core.Text.ofString "builtins")), ("__build_class__", .builtin .buildClass)] }
        [("projected:" ++ profile, checked c space false), ("split:" ++ profile, checked c space true),
          ("focused:" ++ profile, checked c focused false)]))
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''

CONTROLS = {
    'double-delete': b'''before = 1
try:
    raise TypeError
except TypeError as e:
    del e
    marker = 2
    del e
    after = 3
except NameError:
    after = 8
finally:
    late = 4
''',
    'handler-rebind': b'''e = 9
try:
    raise TypeError
except TypeError as e:
    del e
    e = 2
    marker = e
finally:
    late = 4
''',
    'implicit-fallback': b'''try:
    raise TypeError
except TypeError as TypeError:
    marker = 2
try:
    raise TypeError
except TypeError:
    late = 4
''',
    'explicit-fallback': b'''try:
    raise TypeError
except TypeError as TypeError:
    del TypeError
    marker = 2
try:
    raise TypeError
except TypeError:
    late = 4
''',
    'protected-fallback': b'''def write():
    global marker
    marker = 2
try:
    raise TypeError
except TypeError as TypeError:
    write()
    del TypeError
try:
    raise TypeError
except TypeError:
    late = 4
''',
    'only-builtin': b'''before = 1
try:
    del TypeError
    after = 2
finally:
    late = 3
''',
    'body-else-finally': b'''e = 1
marker = 2
try:
    del e
except:
    after = 3
else:
    del marker
finally:
    late = 4
''',
    'after-call': b'''def write():
    global e
    e = 2
try:
    write()
    del e
finally:
    late = 4
''',
}
REFUSAL = b'before = 1\ntry:\n    del e, marker\nfinally:\n    late = 2\n'
NAMES = ('before', 'after', 'e', 'late', 'marker')


def observe(tag, raw, recipe, split):
    module = dict(recipe['__builtins__'])
    child = {'__name__': 'builtins', '__build_class__': __build_class__} if split else module
    env = dict(recipe, __builtins__=module)
    code = compile(raw, tag, 'exec', dont_inherit=True)
    faults, entries = [], []

    def trace(frame, event, args):
        if frame.f_code is code:
            if event == 'call':
                assert frame.f_builtins is module
                env['__builtins__'] = child
            elif event == 'exception':
                faults.append((frame.f_lineno, type(args[1]).__name__, getattr(args[1], 'name', None)))
        elif frame.f_code.co_filename == tag and event == 'call':
            assert frame.f_builtins is child
            entries.append(frame.f_code.co_name)
        return trace
    failure = None
    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        exec(code, env)
    except NameError as error:
        failure = error.name
    finally:
        sys.settrace(previous)
    return dict(missing=failure, faults=faults, entries=entries, caughtName='e' in env,
                shadowsTypeError='TypeError' in env, globals={n: env.get(n) for n in NAMES})


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--observe-only', action='store_true')
    args = parser.parse_args()
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA256
    focused = PREVIOUS['focused'](args.corpus)[0]
    stock = PREVIOUS['H']['recipes'](args.corpus)
    recipes = {f'{lane}:{mask}': recipe for lane in ('projected', 'split') for mask, recipe in stock.items()}
    recipes.update({f'focused:{mask}' if mask.startswith('stock') else mask: recipe
                    for mask, recipe in focused.items()})
    cases = {PIN: raw, **CONTROLS, 'multi-target-refused': REFUSAL}
    snippets = []
    for i, (tag, source) in enumerate(cases.items()):
        text = source.decode()
        _, mark, body = PREVIOUS['H']['EMIT'](ast.parse(text), text).partition('public def pythonSource')
        assert mark
        snippets.append(f'section\nopen Source\nprivate def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval audit {json.dumps(tag)} p{i}\nend\n')
    model = REPLAY['run_batch'](ROOT, LEAN, snippets)
    oracle = {tag: {lane: observe(tag, source, recipe, lane.startswith('split:'))
                    for lane, recipe in recipes.items()} for tag, source in cases.items()}
    args.output.write_text(json.dumps(dict(lean=model, cpython=oracle), indent=2) + '\n')
    if args.observe_only:
        return
    assert 'refused' in model['multi-target-refused']
    for tag in (PIN, *CONTROLS):
        rows = model[tag]
        assert rows['checkedSuite'] == (tag != 'after-call'), (tag, rows)
        assert rows['checkedCalls'] == (tag in ('after-call', 'protected-fallback')), (tag, rows)
        for lane, expected in oracle[tag].items():
            row = rows[lane]
            enters = tag == 'after-call' or tag == 'protected-fallback' and expected['missing'] is None
            assert expected['entries'] == (['write'] if enters else [])
            assert row['sameProvider'] and row['calls'] == expected['entries'], (tag, lane, row)
            assert row['cells'] == int(lane.startswith('split:')) and row['ordinary']['cells'] == row['cells']
            missing = expected['missing']
            if missing is None:
                assert row['completion'] == 'Except.ok ()' and row['ordinary']['completion'].endswith('.normal')
            else:
                for completion in (row['completion'], row['ordinary']['completion']):
                    assert f'nameError "{missing}"' in completion, (tag, lane, completion)
            for view in (row, row['ordinary']):
                assert dict(view['globals']) == expected['globals'], (tag, lane, view, expected)
                assert view['caughtName'] == expected['caughtName'], (tag, lane, view, expected)
                assert view['shadowsTypeError'] == expected['shadowsTypeError'], (tag, lane, view, expected)
    for lane, expected in oracle[PIN].items():
        has_type_error = lane.startswith(('projected:', 'split:'))
        assert expected['faults'] == ([(2, 'TypeError', None)] if has_type_error else
                                     [(2, 'NameError', 'TypeError'), (3, 'NameError', 'TypeError')])
    print(f'1 whole pin, {len(CONTROLS)} reached controls, 1 compiler refusal; 7 focused and 8 broad stock lanes')


if __name__ == '__main__':
    main()
