#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential checks for the protected module integer update and guarded leaf."""

import ast
from pathlib import Path
import runpy
import sys
from textwrap import dedent

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / 'scripts/replay-python-legacy.py'))
EMIT = runpy.run_path(str(ROOT / 'tools/python-source/source_ast.py'))['emit']
LEAN = r'''
open Core.Closure (Heap RuntimeError Value)
open Core.Module.SeededCall (Namespace)

private def errorView : RuntimeError → Json
  | .nameError name => toJson ("NameError", s!"name '{name}' is not defined")
  | error => toJson (reprStr error)

private def names := ["n", "marker", "cleanup", "tail"]

private def view (read : String → Option Value) (heap : Heap) (completion : Json) : Json :=
  let scalar | some (.int i) => toJson i | _ => Json.null
  Json.mkObj [("values", Json.mkObj (names.map fun n => (n, scalar (read n)))),
    ("cells", toJson heap.next), ("completion", completion)]

private def settled {scope : Source.Scope} (state : State scope) : IO Json := do
  let .finished reached completion := state | throw (IO.userError "ordinary fuel")
  let result := match completion with
    | .normal => Json.null
    | .raised error => errorView error
    | other => toJson (reprStr other)
  pure (view reached.globals reached.heap result)

private def observeProtectedUpdate (tag : String) (mode : Nat) (source : Source.Module) : IO Unit := do
  let row ← match compile source with
    | .error error => pure (Json.mkObj [("refused", toJson (reprStr error))])
    | .ok code => do
      let nameError := [("NameError", Core.Module.SeededCall.Value.exceptionClass .nameError)]
      let capture := mode == 2
      let base : Namespace := ⟨[], if mode == 0 then [] else nameError⟩
      let space := if capture then { base with builtins :=
        [("n", .int 100), ("missing_callee", .helper .assertFail)] ++ base.builtins } else base
      let seeds := [(Core.Closure.Class.attributeKey "n", Core.Module.Dictionary.NamespaceValue.atom (.int 9))]
      let (address, heap) := Heap.empty.allocate (Core.Closure.namespaceDictionaryData seeds)
      let ordinarySpace : Namespace := if capture then ⟨[], [("n", .int 9)]⟩ else space
      let start := State.ready (Seeded.callbackSession ordinarySpace (if capture then heap else .empty)) code.instructions
      let rows := code.entries.zipIdx.foldl
        (fun (rows : Core.Closure.Finite.Executor.CodeRows) (entry, key) => rows.insert key entry) ∅
      let ordinary ← settled (runPrefix code.table 512 start).2
      let finite ← settled (runPrefixFinite rows 512 start).2
      let seed := if capture then Seeded.runWithFrameBuiltins space code heap ⟨address.address⟩ else Seeded.run space code
      let result := match seed.completion with
        | .ok () => Json.null
        | .error (.raised (.runtime error)) => errorView error
        | .error other => toJson (reprStr other)
      let seeded := view (fun n => (Core.Module.SeededCall.lookupBinding seed.residual.moduleGlobals n).bind Seeded.ordinaryValue?) seed.heap result
      pure (Json.mkObj [("ordinary", ordinary), ("finite", finite), ("seeded", seeded),
        ("receipts", toJson seed.calls.length)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", row)]).compress)
'''

CASES = {
    'body_else_cleanup': (1, '''
        n = 9
        try:
            n -= -2
        except NameError:
            marker = 80
        else:
            n -= 1
        finally:
            n += 3
        tail = n
    '''),
    'handler_uses_reached_updated_binding': (1, '''
        n = 1
        try:
            n += 2
            lost += 4
        except NameError:
            n += 8
        finally:
            n -= 1
        tail = n
    '''),
    'filter_masks_missing_receiver': (0, '''
        n = 1
        try:
            n += 2
            lost += 4
        except NameError:
            marker = 80
        finally:
            cleanup = n
        tail = 7
    '''),
    'captured_filter_no_ambient_fallback': (2, '''
        try:
            n += 2
            lost += 4
        except NameError:
            marker = 80
        finally:
            cleanup = n
        tail = 7
    '''),
    'captured_handler_only_update_keeps_actual_filter': (2, '''
        n = 1
        try:
            raise absent
        except NameError:
            n += 2
        finally:
            cleanup = n
    '''),
    'cleanup_fault_replaces_original': (0, '''
        n = 5
        try:
            first += 1
        finally:
            n -= 2
            second -= 3
        tail = 9
    '''),
    'guard_short_circuits_and_runs_actual_named_leaf': (1, '''
        x = 1
        try:
            if x or missing_right:
                missing_callee("reached")
        finally:
            cleanup = 2
    '''),
    'captured_guard_callee_has_no_ambient_fallback': (2, '''
        n = 1
        try:
            if n or missing_right:
                missing_callee("reached")
        finally:
            cleanup = n
    '''),
    'guard_false_skips_call': (0, '''
        x = 0
        y = False
        try:
            if x or y:
                missing_callee("not reached")
        finally:
            cleanup = 2
    '''),
    'guard_rhs_miss_masks_leaf_and_filter_masks_guard': (0, '''
        x = 0
        try:
            if x or missing_right:
                missing_callee("not reached")
        except Filter:
            marker = 1
        finally:
            cleanup = 2
    '''),
    'lookup_guard_rhs_before_callee': (0, '''
        x = 0
        try:
            if x or missing_right:
                missing_callee("not reached")
        finally:
            cleanup = 2
    '''),
}
REFUSED_INTAKE = ('n *= 2', 'n += 65', 'n += other', 'a[0] += 1')


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    snippets, expected = [], {}
    for i, (tag, (mode, code)) in enumerate(CASES.items()):
        source = dedent(code).strip() + '\n'
        env = {'__builtins__': ({'NameError': NameError} if mode == 1 else {'n': 9} if mode == 2 else {})}
        error = None
        try:
            exec(compile(source, tag, 'exec', dont_inherit=True), env)
        except NameError as fault:
            error = ['NameError', str(fault)]
        expected[tag] = dict(values={n: env.get(n) for n in ('n', 'marker', 'cleanup', 'tail')},
                             completion=error, cells=int(mode == 2))
        _, marker, module = EMIT(ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def p{i}' + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observeProtectedUpdate "{tag}" {mode} p{i}\nend\n')
    results = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets)
    for tag, row in results.items():
        assert row.get('ordinary') == row.get('finite') == row.get('seeded') == expected[tag], (tag, row, expected[tag])
        assert row['receipts'] == 0, (tag, row)
    for body in REFUSED_INTAKE:
        text = f'try:\n    {body}\nfinally:\n    pass\n'
        try:
            EMIT(ast.parse(text), text)
        except ValueError as error:
            assert 'AugAssign' in str(error), error
        else:
            raise AssertionError(f'unchecked intake: {body}')
    print(f'Protected update: {len(results)} CPython/Ordinary/Finite/Seeded controls; {len(REFUSED_INTAKE)} retained intake refusals')


if __name__ == '__main__':
    main()
