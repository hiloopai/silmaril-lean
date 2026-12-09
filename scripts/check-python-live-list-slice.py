#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare checked list-slice assertions and reached heaps with CPython 3.13.5."""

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
PIN = 'k-python/programs/testslice.py'
SHA256 = '0fb2a62e7292de585d50a565e0e16ade16bdd77db032f2fab13be006b002f404'
PROGRAM = [0, 1, 2, 25, 4, 50, 6, 100, 8, 9]
PIN_CELLS = [PROGRAM] * 6 + [[25, 50, 100]] * 3 + [[]] * 4 + [[100, 50, 25]] * 3 + [PROGRAM[::-1]] * 2
PREFIX_ALLOCATIONS = (1, 1, 6, 9, 13, 16, 18)
# Expected allocation sequence, including lists that Python leaves unreachable.
CASES = {
    'middle_once': ('x = [1, 2]\nassert [1] == x[:1] == [1] == x[:-1]\n', [[1, 2], [1], [1], [1], [1]]),
    'skip_zero': ('x = [1, 2]\nassert [3] == x[:1] == x[::0]\n', [[1, 2], [3], [1]]),
    'skip_missing': ('x = [1]\nassert x[:] == [] == missing[:]\n', [[1], [1], []]),
    'zero_after_true': ('x = [1, 2]\nassert x[:] == x == x[::0]\n', [[1, 2], [1, 2]]),
    'missing_after_true': ('x = [1]\nassert x[:] == x == missing[::0]\n', [[1], [1]]),
    'zero_before_rhs': ('x = [1]\nassert x[::0] == [1]\n', [[1]]),
    'no_receiver_before_zero': ('assert missing[::0] == []\n', []),
    'failed_right_retains_left': ('assert [1] == missing[::0]\n', [[1]]),
    'discard_tail_after_failure': ('x = []\nassert x[:] == [1]\n', [[], [], [1]]),
    'empty_reverse': ('x = []\nassert x[::-1] == [] == x[None:None:-2]\n', [[], [], [], []]),
    'negative_defaults': ('x = [1, 2, 3]\nassert x[::-1] == [3, 2, 1]\nassert x[:-1:-1] == []\n',
                          [[1, 2, 3], [3, 2, 1], [3, 2, 1], [], []]),
    'outsize_clipping': (f'x = [1, 2, 3]\nassert x[{-(2**90)}:{2**90}:{2**90}] == [1]\n', [[1, 2, 3], [1], [1]]),
    'mixed_atoms': ('x = ["λ", False, None, -3]\nassert x[::-1] == [-3, None, 0, "λ"]\n',
                    [['λ', False, None, -3], [-3, None, False, 'λ'], [-3, None, 0, 'λ']]),
    'rebind': ('x = [1]\nx = [2]\nassert x[:] == [2]\n', [[1], [2], [2], [2]]),
    'mutated_alias': ('x = [1]\ny = x\ny.append(2)\nassert x[:] == y == [1, 2]\n', [[1, 2], [1, 2], [1, 2]]),
    'max_display': (f'x = {list(range(128))!r}\nassert x[::-1] == {list(reversed(range(128)))!r}\n',
                    [list(range(128)), list(reversed(range(128))), list(reversed(range(128)))]),
}
COMPILER_REFUSALS = {
    'dynamic_bound': 'x = [1]\nn = 1\nassert x[:n] == x\n',
    'literal_receiver': 'x = [1]\nassert [1][:] == x\n',
    'attribute_receiver': 'assert x.y[:] == []\n',
    'other_relation': 'x = []\nassert x[:] is not x\n',
    'lazy_message_outside': 'x = [1]\nassert x[:] == x, missing()\n',
    'mixed_relation': 'x = []\nassert x[:] == x != [1]\n',
    'too_many_links': 'x = [1]\nassert x[:] == x == x == x == x == x == x\n',
    'too_many_items': f'x = [1]\nassert x[:] == {list(range(129))!r}\n',
}
MODEL_REFUSALS = {
    'nonlist': ('x = 1\nassert x[:] == []\n', 0),
    'nested': ('x = [[1]]\nassert x[:] == []\n', 2),
    'text_receiver': ('x = "abc"\nassert x[:] == []\n', 0),
    'wrong_comparator': ('x = [1]\ny = 1\nassert x[:] == y\n', 2),
}

LEAN = r'''
open Core.Closure (Heap Value)
open Core.Closure.Finite.Executor (CodeRows)

private def elem : Core.Module.TupleDispatch.Element → Json
  | .scalar (.int n) => toJson n
  | .scalar (.bool b) => toJson b
  | .scalar .none => Json.null
  | .text text => (text.utf8Bytes?.bind (fun bytes => String.fromUTF8? ⟨bytes.toArray⟩)).elim Json.null toJson
  | other => toJson (reprStr other)

private def addr : Option Value → Json
  | some (.flatList list) => toJson list.address
  | _ => Json.null

private def snapshot (heap : Heap) (lookup : String → Option Value) : Json := Json.mkObj [
  ("cells", .arr (((List.range heap.next).map fun i => match heap.contents i with
    | some (.flatList list) => (heap.flatListContents? list).elim Json.null (fun items => toJson (items.map elem))
    | some (.flatListData origin items) => (heap.flatListContents? origin).elim Json.null (fun _ => toJson (items.map elem))
    | _ => Json.null).toArray)),
  ("x", addr (lookup "x")), ("y", addr (lookup "y")), ("writes", toJson heap.globalWrites.length),
  ("tail", match lookup "tail" with | some (.int n) => toJson n | _ => Json.null)]

private def stateView {scope : Source.Scope} : State scope → Json
  | .finished s result => Json.mkObj [("result", toJson (reprStr result)), ("state", snapshot s.heap s.globals)]
  | .ready s _ => Json.mkObj [("result", toJson ("ready" : String)), ("state", snapshot s.heap s.globals)]
  | .calling inv _ => match inv.state with
    | .running heap _ _ _ => Json.mkObj [("result", toJson ("calling" : String)),
        ("state", snapshot heap (heap.lookupGlobal inv.globals))]
    | _ => Json.mkObj [("result", toJson ("calling-advanced" : String))]
  | _ => Json.null

private def seedView (obs : Seeded.Observation) : Json :=
  Json.mkObj [("result", toJson (reprStr obs.completion)), ("receipts", toJson obs.calls.length),
    ("state", snapshot obs.heap (fun name => (obs.residual.lookupGlobal name).bind Seeded.ordinaryValue?))]

private def observe (tag : String) (source : Source.Module) : IO Unit := do
  let result := match compile source with
    | .error failure => Json.mkObj [("compiler", toJson (reprStr failure))]
    | .ok compiled =>
      let initial : State compiled.checked.tree.scope := .ready
        (Seeded.callbackSession .empty .empty) compiled.instructions
      let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
      let runO := fun n => stateView (runPrefix compiled.table n initial).2
      let runF := fun n => stateView (runPrefixFinite rows n initial).2
      let (builtins, heap) := Heap.empty.allocate (.namespaceDictionaryData [])
      Json.mkObj [("ordinary", runO 256), ("finite", runF 256), ("prefixes", toJson ((List.range 32).map runO)),
        ("prefix_parity", toJson ((List.range 32).all fun n => runO n == runF n)),
        ("seeded", seedView (Seeded.run .empty compiled)),
        ("captured", seedView (Seeded.runWithFrameBuiltins .empty compiled heap ⟨builtins.address⟩))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", result)]).compress)
'''


def observe(upstream):
    raw = (upstream / 'tests/python/programs/original' / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA256
    sources, hashes = {}, {}
    lines = raw.splitlines(keepends=True)
    for n in range(1, len(lines) + 1):
        prefix = b''.join(lines[:n]); tag = f'{PIN}:{n}'
        hashes[tag], sources[tag] = hashlib.sha256(prefix).hexdigest(), prefix.decode()
    for tag, source in (COMPILER_REFUSALS | {k: v[0] for k, v in (CASES | MODEL_REFUSALS).items()}).items():
        sources[tag] = source + 'tail = 1\n'
    stock, model, snippets = {}, {}, []
    for i, (tag, source) in enumerate(sources.items()):
        env, status = {'__builtins__': {}}, {'tag': 'normal'}
        try:
            exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), env)
        except (AssertionError, ValueError, NameError, TypeError) as error:
            status = dict(tag=type(error).__name__, message=str(error))
        stock[tag] = dict(status, bindings={k: env[k] for k in ('x', 'y', 'tail') if k in env},
                          alias='x' in env and 'y' in env and env['x'] is env['y'])
        _, marker, body = EMIT(ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" p{i}\nend')
    for i in range(0, len(snippets), 16):
        model.update(REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets[i:i + 16]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=stock, lean=model)


def check(report):
    model = report['lean']
    kinds = dict(normal='.normal', AssertionError='assertionError', NameError='nameError "missing"', ValueError='zeroSliceStep')
    for tag, row in model.items():
        cp = report['cpython'][tag]
        if tag in COMPILER_REFUSALS:
            assert 'compiler' in row, (tag, row)
            continue
        assert row['ordinary'] == row['finite'] and row['prefix_parity'], tag
        ordinary, seeded, captured = (row[key] for key in ('ordinary', 'seeded', 'captured'))
        assert seeded['receipts'] == captured['receipts'] == 0, tag
        state, captured_state = ordinary['state'], captured['state']
        assert state == seeded['state'] and state['writes'] == 0 and cp['bindings'].get('tail') == state['tail'], tag
        assert captured_state == dict(state, cells=[None, *state['cells']],
                                      x=state['x'] + 1 if state['x'] is not None else None,
                                      y=state['y'] + 1 if state['y'] is not None else None), tag
        for name in ('x', 'y'):
            if state[name] is not None and tag not in MODEL_REFUSALS:
                assert state['cells'][state[name]] == cp['bindings'][name], (tag, name)
        if tag in MODEL_REFUSALS:
            assert 'unsupportedEqualityOperands' in ordinary['result'] and len(state['cells']) == MODEL_REFUSALS[tag][1], tag
            assert 'unsupported' in seeded['result'] and 'unsupported' in captured['result'], tag
            continue
        assert kinds[cp['tag']] in ordinary['result'], (tag, cp, ordinary)
        if cp['tag'] == 'normal':
            assert seeded['result'] == captured['result'] == 'Except.ok ()', tag
        else:
            assert kinds[cp['tag']] in seeded['result'] and kinds[cp['tag']] in captured['result'], tag
        if tag in CASES:
            assert state['cells'] == CASES[tag][1], (tag, state['cells'])
        else:
            assert tag.startswith(PIN + ':')
            assert state['x'] == 0 and state['cells'] == PIN_CELLS[:PREFIX_ALLOCATIONS[int(tag.rsplit(':', 1)[1]) - 1]], tag
    case = model['mutated_alias']['ordinary']['state']
    assert report['cpython']['mutated_alias']['alias'] and case['x'] == case['y'] == 0, case
    prefixes = model['zero_after_true']['prefixes']
    assert any(row and row['result'] == 'calling' and row['state']['cells'] == [[1, 2]] for row in prefixes)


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
    print(f'{len(report["cpython"])} observations; {len(report["hashes"])} physical-prefix hashes')


if __name__ == '__main__':
    main()
