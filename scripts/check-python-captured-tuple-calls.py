#!/usr/bin/env python3
"""Compare callee-first captured tuple calls with CPython 3.13.5."""

import ast
import runpy
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / 'scripts/replay-python-legacy.py'))
EMIT = runpy.run_path(str(ROOT / 'tools/python-source/source_ast.py'))

LEAN = r'''
open Core.Module.SeededCall (Bindings)

private def checkTupleSite (source : Source.Module) (entries : List Core.Module.Dictionary.NamespaceEntry)
    (globals : Bindings) (status : String) (calls : List String) (lists : Nat) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let ambient := Seeded.stockSliceSeed (Seeded.legacySeed .builtin)
  let space := { ambient with moduleGlobals := globals }
  let (identity, heap) := Core.Closure.Heap.empty.allocate (.namespaceDictionaryData entries)
  let reached := Seeded.runWithFrameBuiltins space compiled heap ⟨identity.address⟩
  let actual := match reached.completion with
    | .ok () => "normal"
    | .error (.raised (.runtime (.nameError name))) => "NameError:" ++ name
    | .error (.raised (.runtime .notCallable)) => "TypeError"
    | _ => "unexpected"
  let marker := Core.Module.SeededCall.lookupBinding reached.residual.moduleGlobals "marker"
  let tail := Core.Module.SeededCall.lookupBinding reached.residual.moduleGlobals "tail"
  let state := match marker, tail with
    | some (.int 7), some (.int 9) => actual == "normal"
    | some (.int 7), none => actual != "normal"
    | _, _ => false
  return state && actual == status && reached.calls.map (·.callee) == calls &&
    reached.lists.objects.size == lists && reached.calls.all (·.observation.caught.isNone) &&
    reached.heap.namespaceDictionaryEntries? ⟨identity.address⟩ == some entries

private def nameKey (name : String) : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)
'''


def main():
    seen = []

    def equal(left, right):
        seen.append((left, right))
        assert left == right

    def truth(value):
        seen.append(value)
        assert value

    # Case tuples carry source, captured bindings, explicit module bindings,
    # delivered completion, receipts, and retained list allocations.
    check = '___assertEqual(tuple(), ())'
    named = '___assertEqual(tuple(missing), ())'
    display = '___assertEqual(tuple([1, 2]), (1, 2))'
    identity = '___assertTrue(u is not v)'
    eq = {'___assertEqual': equal}
    tr = {'___assertTrue': truth}
    cases = [
        (check, {}, {}, 'NameError:___assertEqual', [], 0),
        (check, {}, eq, 'NameError:tuple', [], 0),
        (named, {'tuple': 0}, eq, 'NameError:missing', [], 0),
        (check, {'tuple': 0}, eq, 'TypeError', ['tuple'], 0),
        (check, {'tuple': 0}, eq | {'tuple': tuple}, 'normal', ['tuple', '___assertEqual'], 0),
        (check, {'___assertEqual': 0}, {'tuple': tuple}, 'TypeError', ['tuple', '___assertEqual'], 0),
        (display, {}, {}, 'NameError:___assertEqual', [], 0),
        (display, {}, eq, 'NameError:tuple', [], 0),
        (display, {'tuple': 0}, eq, 'TypeError', ['tuple'], 1),
        (display, {}, eq | {'tuple': tuple}, 'normal', ['tuple', '___assertEqual'], 1),
        ('out = tuple(missing)', {}, {}, 'NameError:tuple', [], 0),
        (identity, {}, {}, 'NameError:___assertTrue', [], 0),
        (identity, {}, tr, 'NameError:u', [], 0),
        ('v = (2,)\n' + identity, {'u': ()}, tr, 'normal', ['___assertTrue'], 0),
    ]
    snippets = []
    known = {equal: '.helper .assertEqual', truth: '.helper .assertTrue', tuple: '.builtin .tuple'}
    for i, (stmt, captured, module, expected, calls, lists) in enumerate(cases):
        source = f'marker = 7\n{stmt}\ntail = 9\n'
        live = dict(captured)
        env = module | {'__builtins__': live}
        seen.clear()
        try:
            exec(compile(source, f'<tuple-check-{i}>', 'exec'), env)
        except NameError as err:
            completion = f'NameError:{err.name}'
        except TypeError:
            completion = 'TypeError'
        else:
            completion = 'normal'
        assert completion == expected and ('tail' in env) == (expected == 'normal'), (stmt, completion, expected)
        assert env['marker'] == 7 and live == captured
        assert len(seen) == int(expected == 'normal'), (stmt, seen)
        def ns(entries, render):
            return '[' + ', '.join(render(k, v) for k, v in entries.items()) + ']'
        entries = ns(captured, lambda k, v: f'(nameKey "{k}", ' +
                     ('.emptyTuple)' if v == () else f'.atom (.int {v}))'))
        globals_ = ns(module, lambda k, v: f'("{k}", {known[v]})')
        receipts = '[' + ', '.join(f'"{name}"' for name in calls) + ']'
        _, mark, lean = EMIT['emit'](ast.parse(source, feature_version=(3, 7)), source).partition('public def pythonSource')
        assert mark
        snippets.append(f'''section
open Source
private def p{i}{lean.replace(' : Module ', ' : Source.Module ', 1)}
#eval IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson "{i}"), ("data",
  toJson (checkTupleSite p{i} {entries} {globals_} "{expected}" {receipts} {lists}))]).compress)
end''')
    results = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets)
    assert results == {str(i): True for i in range(len(cases))}, results
    print(f'{len(cases)} captured tuple precedence, receipt and reached-state checks passed')


if __name__ == '__main__':
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    main()
