#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Match the closed class tuple and constructor-result field profiles with stock CPython."""

import ast
import builtins
from pathlib import Path
import runpy
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / 'scripts/replay-python-legacy.py'))
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-module-class.py'))
EMIT = runpy.run_path(str(ROOT / 'tools/python-source/source_ast.py'))['emit']
LEAN = PEER['LEAN'].split('private def compareClass', 1)[0] + r'''
private def settled {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (state : State scope) : IO Json := do
  let .finished reached completion := state | throw (IO.userError "class statement step budget")
  let error := match completion with
    | .normal => Json.null
    | .raised value => runtimeView value
    | .assertionError => errorView (.empty .assertionError)
    | other => toJson (reprStr other)
  pure (snapshot table reached.heap reached.globals ["C", "x", "marker"] error)

private def observe (tag : String) (stock : Bool) (source : Source.Module) : IO Unit := do
  let result ← match compile source with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let space := if stock then Seeded.linkedClassSeed .empty (Core.Text.ofString "__main__") else .empty
      let initial := State.ready (Seeded.callbackSession space .empty) compiled.instructions
      let rows := compiled.entries.zipIdx.foldl
        (fun (rows : Core.Closure.Finite.Executor.CodeRows) (entry, key) => rows.insert key entry) ∅
      let ordinary ← settled compiled.table (runPrefix compiled.table 512 initial).2
      let finite ← settled compiled.table (runPrefixFinite rows 512 initial).2
      let reached := Seeded.run space compiled
      let error := match reached.completion with
        | .ok () => Json.null
        | .error (.raised (.runtime value)) => runtimeView value
        | .error (.raised value) => value.handlerInstance?.elim (toJson (reprStr value)) errorView
        | .error other => toJson (reprStr other)
      let seeds := snapshot compiled.table reached.heap
        (fun n => (reached.residual.lookupGlobal n).bind Seeded.ordinaryValue?) ["C", "x", "marker"] error
      pure (Json.mkObj [("ordinary", ordinary), ("finite", finite), ("seeded", seeds),
        ("class_receipts", toJson reached.calls.length)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", result)]).compress)
'''

CASES = {
    'closed_repeated_names': (True, 2, '''
        x = 45
        class C:
            x, y, x = 1, 2, 3
        assert C().x == 3
        assert C().y == 2
    '''),
    'initializer_then_instance_lookup': (True, 1, '''
        marker = 0
        class C:
            x, y = 1, 2
            def __init__(self):
                global marker
                marker = 9
                self.x = 4
        assert C().x == 4
    '''),
    'missing_field_after_construction': (True, 1, '''
        class C:
            x, y = 1, 2
        assert C().absent == 4
        marker = 9
    '''),
    'assertion_after_construction': (True, 1, '''
        class C:
            x, y = 1, 2
        assert C().x == 4
        marker = 9
    '''),
    'missing_builder': (False, 0, '''
        x = 45
        class C:
            x, y = 1, 2
        assert C().x == 1
    '''),
    'refuse_live_rhs': (True, None, '''
        x = 8
        class C:
            x, y = 1, x
    '''),
    'refuse_wrong_arity': (True, None, '''
        class C:
            x, y = (1,)
    '''),
    'refuse_reserved_target': (True, None, '''
        class C:
            __module__, x = 'other', 2
    '''),
}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    snippets, expected = [], {}
    for i, (tag, (stock, _, source)) in enumerate(CASES.items()):
        source = textwrap.dedent(source).strip() + '\n'
        env = {'__builtins__': {'__build_class__': builtins.__build_class__}, '__name__': '__main__'} if stock else {'__builtins__': {}}
        error = None
        try:
            exec(compile(source, tag, 'exec', dont_inherit=True), env)
        except (AssertionError, AttributeError, NameError, ValueError) as fault:
            error = [type(fault).__name__, str(fault)]
        expected[tag] = (env, error)
        _, marker, module = EMIT(ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" {str(stock).lower()} p{i}\nend\n')
    results = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets)
    for tag, (_, instances, _) in CASES.items():
        row = results[tag]
        if instances is None:
            assert 'moduleClassProfile' in row.get('rejected', ''), (tag, row)
            continue
        assert 'rejected' not in row, (tag, row)
        reached = row['ordinary']
        assert reached == row['finite'] == row['seeded'] and row['class_receipts'] == 0, (tag, row)
        env, error = expected[tag]
        assert reached['error'] == error, (tag, row, error)
        assert reached['cells'] == (1 + 2 * instances if 'C' in env else 0), (tag, row)
        assert all(reached['bindings'][name] == env.get(name) for name in ('x', 'marker')), (tag, row)
        observed_class = reached['bindings']['C']
        if 'C' in env:
            assert observed_class['fields']['x'] == env['C'].x and observed_class['fields']['y'] == env['C'].y, (tag, row)
        else:
            assert observed_class is None, (tag, row)
    print(f'Class literal unpack: {len(results)} CPython/Ordinary/Finite/Seeded controls matched')


if __name__ == '__main__':
    main()
