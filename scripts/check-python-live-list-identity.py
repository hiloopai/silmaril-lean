#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay a pinned list-identity guard and exact reached-heap controls."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / 'scripts/replay-python-legacy.py'))
EMIT = runpy.run_path(str(ROOT / 'tools/python-source/source_ast.py'))['emit']
PIN = 'lambda-py/python-reference/lists/test_list_identity.py'
SHA256 = '1d64e898a3154c604a459c0bbc4219fabb1ee017b842c1193f25a3ebaa5efc96'

# Explicit Exception in the test preamble is a control, never a fixture input.
CLASS_CONTROLS = {'same_alias_raises', 'reached_text'}
CASES = {
    'distinct_zero': ('if [] is []: raise absent("unreached")\n', [[], []]),
    'distinct_nonempty': ('if not ([9] is not [9]): raise absent("unreached")\n', [[9], [9]]),
    'distinct_reached': ('if [9] is not [9]: raise absent("reached")\n', [[9], [9]]),
    'same_alias_skips': ('x = [1]\ny = x\ny.append(2)\nif not (x is y): raise absent("unreached")\n', [[1, 2]]),
    'same_alias_raises': ('x = [1]\ny = x\nif x is y: raise Exception("still aliases")\n', [[1]]),
    'different_owners': ('x = [1]\ny = [1]\nif x is y: raise absent("unreached")\n', [[1], [1]]),
    'reached_text': ('message = "real payload λ"\nif [] is not []: raise Exception(message)\n', [[], []]),
    'slice_fresh': ('x = [1]\ny = x\ny.append(2)\nif x[:] is y: raise absent("unreached")\n', [[1, 2], [1, 2]]),
    'left_and_right_slice': ('x = [1, 3]\nif x[::-1] is x[::-1]: raise absent("unreached")\n', [[1, 3], [3, 1], [3, 1]]),
    'left_slice_zero': ('x = [1]\nif x[::0] is []: raise absent("unreached")\n', [[1]]),
    'right_slice_zero': ('x = [1]\nif [0] is x[::0]: raise absent("unreached")\n', [[1], [0]]),
    'first_lookup_failure': ('if missing is [0]: raise absent("unreached")\n', []),
    'second_lookup_failure': ('if [0] is missing: raise absent("unreached")\n', [[0]]),
    'branch_callee_first': ('if [] is not []: raise absent(missing)\n', [[], []]),
    'branch_argument_first': ('e = 7\nif [] is not []: raise e(missing)\n', [[], []]),
    'branch_not_callable': ('e = 7\nif [] is not []: raise e("reached")\n', [[], []]),
    'scope_limit': (f'x = {[0] * 128!r}\nif x is x[:]: raise absent("unreached")\n', [[0] * 128, [0] * 128]),
}
FAULTS = {
    'not_list': ('x = 1\nif x is []: raise absent("unreached")\n', [[]]),
    'nonflat': ('x = [[1]]\nif x is x: raise absent("outside checked list shape")\n', [[1], None]),
}
REFUSALS = {
    'equality': 'x = [1]\nif x == x: raise absent("outside profile")\n',
    'multiple_links': 'if [] is not [] is not []: raise absent("outside profile")\n',
    'else_arm': 'x = []\nif x is []: raise absent("unreached")\nelse: x = [1]\n',
    'call_guard': 'if f() is []: raise absent("outside profile")\n',
    'nonraise_branch': 'x = []\nif x is not []: x = [1]\n',
    'arbitrary_raise': 'if [] is not []: raise absent(f())\n',
}

LEAN = r'''
open Core.Closure (Heap Value)
open Core.Closure.Finite.Executor (CodeRows)
open Core.Module.SeededCall (Namespace)

private def string (text : Core.Text) : Json :=
  (text.utf8Bytes?.bind (fun bs => String.fromUTF8? ⟨bs.toArray⟩)).elim Json.null toJson

private def item : Core.Module.TupleDispatch.Element → Json
  | .scalar (.int n) => toJson n
  | other => toJson (reprStr other)

private def listAddr : Option Value → Json
  | some (.flatList x) => toJson x.address
  | _ => Json.null

private def cell (heap : Heap) (i : Nat) : Json :=
  match heap.contents i with
  | some (.flatList witness) | some (.flatListData witness _) =>
    (heap.flatListContents? witness).elim Json.null (fun xs => toJson (xs.map item))
  | _ => Json.null

private def snapshot (heap : Heap) (resolve : String → Option Value) : Json := Json.mkObj [
  ("cells", toJson ((List.range heap.next).map (cell heap))), ("writes", toJson heap.globalWrites.length),
  ("x", listAddr (resolve "x")), ("y", listAddr (resolve "y")),
  ("tail", match resolve "tail" with | some (.int n) => toJson n | _ => Json.null)]

private def ordinaryResult : Completion → Json
  | .raised (.explicitException msg) => Json.mkObj [("Exception", string msg)]
  | other => toJson (reprStr other)

private def stateSnapshot {scope : Source.Scope} : State scope → Json
  | .finished s completion => Json.mkObj [("result", ordinaryResult completion), ("state", snapshot s.heap s.globals)]
  | .ready s _ => Json.mkObj [("result", toJson ("ready" : String)), ("state", snapshot s.heap s.globals)]
  | _ => Json.null

private def seededResult : Except Seeded.ModuleFailure Unit → Json
  | .error (.raised (.runtime (.explicitException msg))) => Json.mkObj [("Exception", string msg)]
  | other => toJson (reprStr other)

private def seededView (obs : Seeded.Observation) : Json := Json.mkObj [
  ("result", seededResult obs.completion), ("receipts", toJson obs.calls.length),
  ("state", snapshot obs.heap (fun name => (obs.residual.lookupGlobal name).bind Seeded.ordinaryValue?))]

private def observe (tag : String) (prelude : Bool) (source : Source.Module) : IO Unit := do
  let row := match compile source with
    | .error failure => Json.mkObj [("compiler", toJson (reprStr failure))]
    | .ok compiled =>
      let initial := if prelude then (.empty : Namespace).bindGlobal "Exception" (.exceptionClass .exception) else .empty
      let state : State compiled.checked.tree.scope := .ready (Seeded.callbackSession initial .empty) compiled.instructions
      let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
      let ordinary := fun fuel => stateSnapshot (runPrefix compiled.table fuel state).2
      let finite := fun fuel => stateSnapshot (runPrefixFinite rows fuel state).2
      let (object, heap) := Heap.empty.allocate (.namespaceDictionaryData [])
      Json.mkObj [("ordinary", ordinary 256), ("finite", finite 256),
        ("prefixes", toJson ((List.range 32).map ordinary)),
        ("prefix_parity", toJson ((List.range 32).all fun n => ordinary n == finite n)),
        ("seeded", seededView (Seeded.run initial compiled)),
        ("capture", seededView (Seeded.runWithFrameBuiltins initial compiled heap ⟨object.address⟩))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", row)]).compress)
'''


def observe(upstream):
    raw = (upstream / 'tests/python/programs/original' / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA256
    assert len(raw.splitlines()) == 1
    sources = {PIN + ':1': raw.decode()}
    sources.update({tag: source + 'tail = 1\n' for tag, source in
                    (REFUSALS | {key: value[0] for key, value in (CASES | FAULTS).items()}).items()})
    model, cp, snippets = {}, {}, []
    for i, (tag, source) in enumerate(sources.items()):
        env = {'__builtins__': {}, **({'Exception': Exception} if tag in CLASS_CONTROLS else {})}
        status = {'tag': 'normal'}
        try:
            exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), env)
        except Exception as error:
            status = dict(tag=type(error).__name__, message=str(error))
        cp[tag] = dict(status, bindings={k: env[k] for k in ('x', 'y', 'tail') if k in env},
                       aliases='x' in env and 'y' in env and env['x'] is env['y'])
        _, marker, body = EMIT(ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" {str(tag in CLASS_CONTROLS).lower()} p{i}\nend')
    for i in range(0, len(snippets), 16):
        model.update(REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets[i:i + 16]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes={PIN + ':1': SHA256}, cpython=cp, lean=model)


def check(report):
    expected = CASES | FAULTS | {PIN + ':1': ('', [[], []])}
    for tag, row in report['lean'].items():
        cp = report['cpython'][tag]
        if tag in REFUSALS:
            assert 'compiler' in row, (tag, row)
            continue
        assert row['ordinary'] == row['finite'] and row['prefix_parity'], tag
        ordinary, seeded, capture = (row[key] for key in ('ordinary', 'seeded', 'capture'))
        state = ordinary['state']
        assert seeded['receipts'] == capture['receipts'] == 0 and state['writes'] == 0, tag
        assert state == seeded['state'], tag
        assert state['tail'] == (None if tag in FAULTS else cp['bindings'].get('tail')), tag
        assert capture['state'] == dict(state, cells=[None, *state['cells']],
                                        x=state['x'] + 1 if state['x'] is not None else None,
                                        y=state['y'] + 1 if state['y'] is not None else None), tag
        assert state['cells'] == expected[tag][1], (tag, state)
        if state['x'] is not None and state['y'] is not None:
            assert (state['x'] == state['y']) == cp['aliases'], tag
        if tag in FAULTS:
            assert 'unsupportedEqualityOperands' in ordinary['result'] and all('unsupported' in r['result'] for r in (seeded, capture)), tag
        elif cp['tag'] == 'normal':
            assert ordinary['result'].endswith('.normal') and seeded['result'] == capture['result'] == 'Except.ok ()', tag
        elif cp['tag'] == 'Exception':
            assert all(r['result'] == {'Exception': cp['message']} for r in (ordinary, seeded, capture)), tag
        else:
            kind = {'ValueError': 'zeroSliceStep', 'TypeError': 'notCallable'}.get(cp['tag'])
            if cp['tag'] == 'NameError':
                kind = f'nameError "{cp["message"].split(chr(39))[1]}"'
            assert kind is not None and all(kind in r['result'] for r in (ordinary, seeded, capture)), (tag, cp, row)
    exact = report['lean'][PIN + ':1']['prefixes']
    assert exact[0]['result'] == 'ready' and exact[0]['state']['cells'] == []
    assert exact[1]['result'] == 'ready' and exact[1]['state']['cells'] == [[], []]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    report = observe(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    if not args.baseline:
        check(report)
    print(f'{len(report["cpython"])} observations; {len(report["hashes"])} physical-prefix hash')


if __name__ == '__main__':
    main()
