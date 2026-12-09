#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare lazy list-pair assertion messages with pinned CPython 3.13.5."""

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
PINS = {
    'k-python/programs/testassign8.py': '86cf08e0c76cdbe3183fcf2dc5cc57265263607bd54df9069234826527aaa66d',
    'k-python/programs/testassign9.py': 'd469a40eacdfc91b0b962db4b8207e22f2cec92afab85448df05001b9fca93a3',
}
SETUP = 'x, *a, z = (0, 1, 2)\n'
TESTS = {
    'skip': 'assert x == 0 and a == [1], (absent, [99])',
    'first_false': 'assert x == 9 and skipped == [1], (a, [7])',
    'last_false': 'assert x == 0 and a == [7], (a, [7])',
    'alias': 'assert x == 9 and z == 2, (a, a)',
    'left_missing': 'assert x == 9 and z == 2, (absent, [7])',
    'right_missing': 'assert x == 9 and z == 2, ([7], absent)',
    'test_error': 'assert x == 0 and [7] == missing, (absent, [99])',
    'mixed': 'assert x == 9 and z == 2, (x, [7])',
    'mixed_missing': 'assert x == 9 and z == 2, (x, absent)',
    'call_refusal': 'assert x == 0 and z == 2, (a, f())',
    'or_refusal': 'assert x == 0 or z == 2, (a, [7])',
    'rebound': 'a = [5]\nassert x == 9 and z == 2, (a, [7])',
}
LEAN = r'''
open Core.Closure (Heap Value)
open Core.Closure.Finite.Executor (CodeRows)

private def element : Core.Module.TupleDispatch.Element → Json
  | .scalar (.int n) => toJson n
  | value => toJson (reprStr value)

private def tupleView (tuple : Core.Closure.ListPairTuple) : Json :=
  toJson [tuple.identity.address, tuple.left.address, tuple.right.address]

private def cell (heap : Heap) (i : Nat) : Json :=
  match heap.contents i with
  | some (.flatList list) => Json.mkObj [("list", toJson ((heap.flatListContents? list).map (List.map element)))]
  | some (.listPairTuple tuple) => Json.mkObj [("tuple", tupleView tuple)]
  | _ => Json.null

private def terminal (heap : Heap) (globals : String → Option Value) : Json := Json.mkObj [
  ("cells", toJson ((List.range heap.next).map (cell heap))), ("writes", toJson heap.globalWrites.length),
  ("a", match globals "a" with | some (.flatList list) => toJson list.address | _ => Json.null),
  ("tail", match globals "tail" with | some (.int n) => toJson n | _ => Json.null)]

private def observation {scope : Source.Scope} : State scope → Json
  | .finished s (.raised (.raisedInstance (.assertionListTuple payload))) =>
    Json.mkObj [("tag", toJson ("AssertionError" : String)), ("payload", tupleView payload),
      ("state", terminal s.heap s.globals)]
  | .finished s result => Json.mkObj [("tag", toJson (reprStr result)), ("state", terminal s.heap s.globals)]
  | .ready s _ => Json.mkObj [("tag", toJson ("ready" : String)), ("state", terminal s.heap s.globals)]
  | .calling inv _ => match inv.state with
    | .running heap _ _ _ => Json.mkObj [("tag", toJson ("calling" : String)),
        ("state", terminal heap (heap.lookupGlobal inv.globals))]
    | _ => Json.mkObj [("tag", toJson ("calling-advanced" : String))]
  | _ => Json.null

private def seededTag : Except Seeded.ModuleFailure Unit → Json
  | .error (.raised (.runtime (.raisedInstance (.assertionListTuple payload)))) => tupleView payload
  | other => toJson (reprStr other)

private def observe (tag : String) (source : Source.Module) : IO Unit := do
  let row := match compile source with
    | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
    | .ok compiled =>
      let initial : State compiled.checked.tree.scope := .ready
        (Seeded.callbackSession .empty .empty) compiled.instructions
      let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
      let byOrdinary := fun n => observation (runPrefix compiled.table n initial).2
      let byFinite := fun n => observation (runPrefixFinite rows n initial).2
      let seed := Seeded.run .empty compiled .empty
      let globals name := (seed.residual.lookupGlobal name).bind Seeded.ordinaryValue?
      let (capture, heap) := Core.Closure.Heap.empty.allocate (.namespaceDictionaryData [])
      let ambient : Core.Module.SeededCall.Namespace := ⟨[], [("absent", .int 99)]⟩
      let captured := Seeded.runWithFrameBuiltins ambient compiled heap ⟨capture.address⟩
      Json.mkObj [("ordinary", byOrdinary 256), ("finite", byFinite 256), ("prefixes", toJson (List.range 12 |>.map byOrdinary)),
        ("prefix_parity", toJson ((List.range 12).all fun n => byOrdinary n == byFinite n)),
        ("seeded", seededTag seed.completion), ("seeded_state", terminal seed.heap globals),
        ("receipts", toJson seed.calls.length), ("captured", seededTag captured.completion),
        ("captured_receipts", toJson captured.calls.length)]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", row)]).compress)
'''


def observe(upstream):
    sources = {tag: SETUP + test + '\ntail = 1\n' for tag, test in TESTS.items()}
    hashes = {}
    for pin, digest in PINS.items():
        raw = (upstream / 'tests/python/programs/original' / pin).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest, pin
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines) + 1):
            prefix = b''.join(lines[:n]); tag = f'{pin}:{n}'
            hashes[tag] = hashlib.sha256(prefix).hexdigest()
            sources[tag] = prefix.decode()
    stock, model, snippets = {}, {}, []
    emitter = PEER['PEER']['EMIT']; replay = PEER['REPLAY']
    for i, (tag, source) in enumerate(sources.items()):
        scope, status = {'__builtins__': {}}, {'tag': 'normal'}
        try:
            exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), scope)
        except AssertionError as error:
            assert len(error.args) == 1
            pair = error.args[0]
            status = dict(tag='AssertionError', args=error.args, first_is_a=pair[0] is scope.get('a'),
                          aliases=pair[0] is pair[1])
        except NameError as error:
            status = dict(tag='NameError', name=error.name)
        stock[tag] = dict(status, tail=scope.get('tail'))
        _, marker, body = emitter(ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" p{i}\nend')
    for i in range(0, len(snippets), 16):
        model.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + LEAN, snippets[i:i + 16]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=stock, lean=model)


def check(report):
    for tag, row in report['lean'].items():
        cp = report['cpython'][tag]
        if tag in ('call_refusal', 'or_refusal'):
            assert cp['tag'] == 'normal' and 'assertionMessage' in row['compiler'], tag
            continue
        assert row['ordinary'] == row['finite'] and row['prefix_parity'], tag
        assert row['receipts'] == row['captured_receipts'] == 0, tag
        ordinary = row['ordinary']; state = ordinary['state']; cells = state['cells']
        assert state == row['seeded_state'] and cp['tail'] == state['tail'] and state['writes'] == 0, tag
        if tag == 'mixed':
            assert len(cells) == 2 and 'unsupportedAssertionMessage' in ordinary['tag'], tag
            assert row['seeded'].endswith('.unsupported)'), tag
        elif cp['tag'] == 'normal':
            assert ordinary['tag'].endswith('.normal') and row['seeded'] == 'Except.ok ()', tag
        elif cp['tag'] == 'NameError':
            assert cp['name'] in ordinary['tag'] and cp['name'] in row['seeded'], tag
            assert f'nameError "{cp["name"]}"' in row['captured'], tag
            assert all('tuple' not in cell for cell in cells), tag
        else:
            assert ordinary['tag'] == 'AssertionError' and cp['tag'] == 'AssertionError', tag
            payload = ordinary['payload']; t, left, right = payload
            assert row['seeded'] == payload and row['captured'] == [i + 1 for i in payload], tag
            assert cells[t]['tuple'] == payload and [cells[left]['list'], cells[right]['list']] == list(cp['args'][0]), tag
            assert (left == state['a']) == cp['first_is_a'] and (left == right) == cp['aliases'], tag
    data = report['lean']
    for tag, count in {'skip': 2, 'first_false': 3, 'last_false': 4, 'alias': 2, 'left_missing': 1,
                       'right_missing': 2, 'test_error': 2, 'mixed_missing': 1, 'rebound': 4,
                       'k-python/programs/testassign8.py:2': 2}.items():
        assert len(data[tag]['ordinary']['state']['cells']) == count, tag
    assert data['last_false']['ordinary']['payload'] == [3, 0, 2]
    assert data['right_missing']['ordinary']['state']['cells'] == [{'list': [1]}, {'list': [7]}]
    paused = next(p for p in data['last_false']['prefixes'] if p['tag'] == 'calling')
    assert paused['state']['cells'] == [{'list': [1]}] and paused['state']['tail'] is None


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
    print(f'{len(report["cpython"])} observations; {len(report["hashes"])} physical-prefix hashes')


if __name__ == '__main__':
    main()
