#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay pinned starred assignments from an actually empty Python namespace."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import warnings

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-linked-name-augment.py'))
UPSTREAM = 'tests/python/programs/original/'
PINS = {
    'k-python/programs/testassign6.py': '856c8181badff16d9210c4c1627bac4533c4c598c98065ac1008c626ea0c6442',
    'k-python/programs/testassign7.py': '093626da0d18a681d9197b6257f21133f2384911bf7fd5a4ffff1bd22f3ae383',
    'k-python/programs/testassign8.py': '86cf08e0c76cdbe3183fcf2dc5cc57265263607bd54df9069234826527aaa66d',
    'k-python/programs/testassign9.py': 'd469a40eacdfc91b0b962db4b8207e22f2cec92afab85448df05001b9fca93a3',
    'k-python/programs/testassign10.py': '9266e2c9e13d6e5728b615282cae72ca810461547f4c5fff44d3f486ec9c26c1',
    'lambda-py/python-reference/lists/test_list_identity.py': '1d64e898a3154c604a459c0bbc4219fabb1ee017b842c1193f25a3ebaa5efc96',
    'lambda-py/python-reference/scope/destructuring-bind.py': '9a8cc8356449a5c8f3d252bef745df3e999ed205c1859c33251a750e9d4df586',
}
CONTROLS = {
    'split': '[x, *y, z] = (1, -2, 3, 4)\nassert x == 1 and y == [-2, 3] and z == 4\n',
    'fresh': 'x, *a, z = (1, 2)\nx, *b, z = (1, 2)\nassert a == [] and b == []\n',
    'repeated': 'x, *x, x = (1, 2, 3, 4)\nassert x == 4\n',
    'list_last': 'x, *y, z = (1, 2)\nassert x == 1 and y == [1]\ntail = 1\n',
    'skip_list': 'x, *y, z = (1, 2)\nassert x == 0 and absent == []\ntail = 1\n',
    'missing_list': 'x, *y, z = (1, 2)\nassert x == 1 and absent == []\ntail = 1\n',
    'live_list': 'x, *y, z = (1, 2)\ny = [9]\nassert x == 1 and y == [9]\n',
    'short': 'x, *y, z = (1,)\n',
    'dynamic': 'a = (1, 2)\nx, *y, z = a\n',
    'attribute_target': 'x, *o.y, z = (1, 2, 3)\n',
    'nested_target': '(x, *y), z = ((1, 2), 3)\n',
}
NAMES = ('a', 'b', 'c', 'x', 'y', 'z', 'tail')
LEAN = r'''
open Core.Closure (Heap Value)
open Core.Closure.Finite.Executor (CodeRows)

private def element : Core.Module.TupleDispatch.Element → Json
  | .scalar (.int n) => toJson n
  | value => toJson (reprStr value)

private def valueView (heap : Heap) : Option Value → Json
  | some (.int n) => toJson n
  | some (.flatList ref) => Json.mkObj [("address", toJson ref.address),
    ("items", toJson ((heap.flatListContents? ref).map (List.map element)))]
  | some value => toJson (reprStr value)
  | none => Json.null

private def names := ["a", "b", "c", "x", "y", "z", "tail"]

private def snapshot (heap : Heap) (globals : String → Option Value) : Json := Json.mkObj [
  ("next", toJson heap.next), ("writes_empty", toJson heap.globalWrites.isEmpty),
  ("bindings", Json.mkObj (names.map fun name => (name, valueView heap (globals name))))]

private def outcome {scope : Source.Scope} : State scope → Json
  | .finished reached completion => Json.mkObj [("completion", toJson (reprStr completion)),
    ("state", snapshot reached.heap reached.globals)]
  | .ready reached _ => Json.mkObj [("live", toJson true), ("state", snapshot reached.heap reached.globals)]
  | _ => Json.null

private def observe (tag : String) (source : Source.Module) : IO Unit := do
  let result := match compile source with
    | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
    | .ok compiled =>
      let (_, heap) := Heap.empty.allocate (.int 37)
      let initial : State compiled.checked.tree.scope := .ready (Seeded.callbackSession .empty heap) compiled.instructions
      let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
      let observePrefix := fun n => outcome (runPrefix compiled.table n initial).2
      let finite := fun n => outcome (runPrefixFinite rows n initial).2
      let run := Seeded.run .empty compiled heap
      let bound name := (run.residual.lookupGlobal name).bind Seeded.ordinaryValue?
      Json.mkObj [("ordinary", observePrefix 256), ("finite", finite 256),
        ("prefix_parity", toJson ((List.range 16).all fun n => observePrefix n == finite n)),
        ("before", observePrefix 0), ("first", observePrefix 1),
        ("seeded", toJson (reprStr run.completion)), ("receipts", toJson (run.calls.map (·.callee))),
        ("seeded_state", snapshot run.heap bound)]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", result)]).compress)
'''


def observe(upstream):
    cases, hashes = dict(CONTROLS), {}
    for pin, digest in PINS.items():
        raw = (upstream / UPSTREAM / pin).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest, pin
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines) + 1):
            text = b''.join(lines[:n]); tag = f'{pin}:{n}'
            hashes[tag] = hashlib.sha256(text).hexdigest()
            try:
                compile(text, tag, 'exec', dont_inherit=True, optimize=0)
            except SyntaxError:
                continue
            cases[tag] = text.decode()
    stock, model, intake, snippets = {}, {}, {}, []
    for i, (tag, source) in enumerate(cases.items()):
        scope, exc = {'__builtins__': {}}, None
        try:
            exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), scope)
        except Exception as error:
            exc = [type(error).__name__, str(error)]
        stock[tag] = dict(error=exc, bindings={n: scope[n] if isinstance(scope.get(n), (int, list)) else None for n in NAMES},
                          lists_distinct=type(scope.get('a')) is list and type(scope.get('b')) is list and scope['a'] is not scope['b'])
        try:
            _, marker, body = PEER['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        except ValueError as error:
            intake[tag] = str(error)
            continue
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" p{i}\nend')
    replay = PEER['REPLAY']
    for i in range(0, len(snippets), 24):
        model.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + LEAN, snippets[i:i + 24]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=stock, lean=model, intake=intake)


def check(report):
    assert all('unsupported Starred' in report['intake'][tag] for tag in ('attribute_target', 'nested_target'))
    for tag in ('short', 'dynamic'):
        assert 'statementProfile' in report['lean'][tag]['compiler'], tag
    normal = {'split': 3, 'fresh': 5, 'repeated': 2, 'live_list': 4,
              'k-python/programs/testassign8.py:1': 2, 'k-python/programs/testassign8.py:2': 3,
              'k-python/programs/testassign9.py:1': 2,
              'k-python/programs/testassign9.py:2': 3}
    errors = {'list_last': ('AssertionError', 3, 'assertionError'), 'skip_list': ('AssertionError', 2, 'assertionError'),
              'missing_list': ('NameError', 2, 'nameError "absent"')}
    for tag in normal.keys() | errors.keys():
        row, cp = report['lean'][tag], report['cpython'][tag]
        reached = row['ordinary']['state']
        assert row['ordinary'] == row['finite'] and row['prefix_parity'], tag
        assert row['seeded_state'] == reached and not row['receipts'] and reached['writes_empty'], tag
        assert {k: v['items'] if isinstance(v, dict) else v for k, v in reached['bindings'].items()} == cp['bindings'], tag
        assert row['before']['live'] and row['before']['state']['next'] == 1, tag
        assert row['first']['live'] and row['first']['state']['next'] == 2, tag
        if tag in normal:
            assert cp['error'] is None and reached['next'] == normal[tag], tag
            assert row['ordinary']['completion'].endswith('.normal') and row['seeded'] == 'Except.ok ()', tag
        else:
            kind, next_address, fragment = errors[tag]
            assert cp['error'][0] == kind and reached['next'] == next_address, tag
            assert all(fragment in stop for stop in (row['ordinary']['completion'], row['seeded'])), tag
    fresh = report['lean']['fresh']['seeded_state']['bindings']
    assert fresh['a']['address'] != fresh['b']['address'] and report['cpython']['fresh']['lists_distinct']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    warnings.simplefilter('ignore', SyntaxWarning)
    report = observe(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    if not args.baseline:
        check(report)
    print(f'{len(report["cpython"])} observations; {len(report["hashes"])} physical-prefix hashes; {len(report["intake"])} intake refusals')


if __name__ == '__main__':
    main()
