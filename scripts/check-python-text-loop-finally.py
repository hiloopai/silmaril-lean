#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check reached text-guard loop cleanup against unchanged CPython prefixes."""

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
PREFIX = 'tests/python/programs/original/lambda-py/python-reference/exceptions'
PINS = {
    'while-break-finally.py': '2d268098af2cca4330d20132f4145e572e457ae0b1ae287a910cb14de51ad52e',
    'while-continue-finally.py': '2b332402ad2a278e8bf311c062272ff6ce7208200b6aea03a73ab218aa2af842',
}
NAMES = ('chk', 'marker', 'tail')
CASES = {
    'cleanup_before_break': 'while True:\n try:\n  chk = "λ"\n  break\n finally:\n  if chk == "λ":\n   marker = "seen"\n  tail = 1\nelse:\n marker = missing\n',
    'cleanup_before_continue': 'chk = "start"\nwhile True:\n if chk == "again":\n  break\n try:\n  chk = "body"\n  continue\n finally:\n  if chk == "body":\n   chk = "again"\n',
    'first_read_raises': 'while True:\n try:\n  if chk == "unbound":\n   break\n finally:\n  marker = "cleanup"\n',
    'cleanup_read_replaces_break': 'while True:\n try:\n  marker = "body"\n  break\n finally:\n  if chk == "unbound":\n   tail = 1\n',
    'cleanup_read_replaces_error': 'while True:\n try:\n  tail = missing_body\n finally:\n  marker = "cleanup"\n  if chk == "unbound":\n   tail = 1\n',
    'false_skips_error': 'while True:\n chk = "old"\n if chk == "new":\n  tail = missing\n break\n',
    'surrogate': 'while True:\n chk = "\\ud800"\n if chk == "\\ud800":\n  break\n tail = missing\n',
    'tag_fault': 'while True:\n try:\n  chk = 1\n  if chk == "1":\n   tail = missing\n  break\n finally:\n  marker = "cleanup"\n',
    'bound_fault': f'chk = {"a" * 129!r}\nwhile True:\n try:\n  if chk == "a":\n   tail = missing\n  break\n finally:\n  marker = "cleanup"\n',
    'refuse_literal_size': f'while True:\n chk = {"a" * 129!r}\n break\n',
    'refuse_test_size': f'while True:\n if chk == {"a" * 129!r}:\n  pass\n break\n',
    'refuse_other_while': 'chk = "a"\nwhile chk == "a":\n break\n',
    'refuse_unchecked_tail': 'while True:\n break\n hidden_call()\n',
}

LEAN = r'''
open Core.Closure (Heap Value)
open Core.Closure.Finite.Executor (CodeRows)

private def binding : Option Value → Json
  | some (.int n) => toJson n
  | some (.text text) => toJson (text.points.map UInt32.toNat)
  | _ => Json.null

private def names := ["chk", "marker", "tail"]

private def snapshot (heap : Heap) (resolve : String → Option Value) : Json := Json.mkObj [
  ("next", toJson heap.next), ("writes", toJson heap.globalWrites.length),
  ("globals", Json.mkObj (names.map fun name => (name, binding (resolve name))))]

private def ordinaryView {scope : Source.Scope} : State scope → Json
  | .finished s done => Json.mkObj [("result", toJson (reprStr done)), ("state", snapshot s.heap s.globals)]
  | .ready s _ => Json.mkObj [("result", toJson ("ready" : String)), ("state", snapshot s.heap s.globals)]
  | _ => Json.null

private def seededView (obs : Seeded.Observation) : Json := Json.mkObj [
  ("result", toJson (reprStr obs.completion)), ("receipts", toJson (obs.calls.map (·.callee))),
  ("state", snapshot obs.heap (fun name => (obs.residual.lookupGlobal name).bind Seeded.ordinaryValue?))]

private def observe (tag : String) (source : Source.Module) : IO Unit := do
  let row := match compile source with
    | .error failure => Json.mkObj [("compiler", toJson (reprStr failure))]
    | .ok compiled =>
      let initial := State.ready (Seeded.callbackSession .empty .empty) compiled.instructions
      let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
      let ordinary := fun n => ordinaryView (runPrefix compiled.table n initial).2
      let finite := fun n => ordinaryView (runPrefixFinite rows n initial).2
      let (object, heap) := Heap.empty.allocate (.namespaceDictionaryData [])
      let run := fun space => seededView (Seeded.run space compiled)
      Json.mkObj [("ordinary", ordinary 128), ("finite", finite 128),
        ("prefixes", toJson ((List.range 32).map ordinary)),
        ("prefix_parity", toJson ((List.range 32).all fun n => ordinary n == finite n)),
        ("empty", run .empty), ("builtin", run (Seeded.legacySeed .builtin)),
        ("preamble", run (Seeded.legacySeed .preamble)),
        ("capture", seededView (Seeded.runWithFrameBuiltins .empty compiled heap ⟨object.address⟩)),
        ("cutoffs", toJson (if tag == "cleanup_before_break" then
          (List.range 16).map (fun n => seededView (Seeded.run .empty compiled .empty n)) else []))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", row)]).compress)
'''


def shape(env):
    return {name: [ord(c) for c in value] if isinstance(value := env.get(name), str) else value for name in NAMES}


class ProbeCutoff(BaseException):
    pass


def execute(text, tag, env):
    code = compile(text, tag, 'exec', dont_inherit=True, optimize=0)
    remaining = 2000

    def trace(frame, event, _):
        nonlocal remaining
        if frame.f_code == code and event == 'line':
            remaining -= 1
            if not remaining:
                raise ProbeCutoff('line budget')
        return trace

    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        exec(code, env)
    except (Exception, ProbeCutoff) as exc:
        return [type(exc).__name__, str(exc)]
    finally:
        sys.settrace(previous)
    return None


def observe(upstream):
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](upstream)
    profiles = {'empty': {'__builtins__': {}}, 'builtin': {'__builtins__': helpers},
                'preamble': {'__builtins__': {}, **helpers}}
    sources, hashes, model, cp, snippets = dict(CASES), {}, {}, {}, []
    for name, digest in PINS.items():
        raw = (upstream / PREFIX / name).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines) + 1):
            part = b''.join(lines[:n])
            tag = f'{name}:{n}'
            hashes[tag] = hashlib.sha256(part).hexdigest()
            try:
                compile(part, tag, 'exec', dont_inherit=True, optimize=0)
            except SyntaxError:
                continue
            sources[tag] = part.decode()
    for i, (tag, text) in enumerate(sources.items()):
        cp[tag] = {}
        for profile, values in profiles.items():
            env = dict(values, __builtins__=dict(values['__builtins__']))
            error = execute(text, tag, env)
            cp[tag][profile] = dict(error=error, globals=shape(env))
        _, sep, body = EMIT(ast.parse(text), text).partition('public def pythonSource')
        assert sep, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" p{i}\nend')
    for i in range(0, len(snippets), 16):
        model.update(REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets[i:i+16]))
    return dict(revision=subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=cp, lean=model)


def check(report):
    for tag, row in report['lean'].items():
        if tag.startswith('refuse_'):
            assert 'statementProfile' in row.get('compiler', ''), (tag, row)
            continue
        ordinary = row['ordinary']
        assert ordinary == row['finite'] and row['prefix_parity'], tag
        assert ordinary['state'] == row['empty']['state'], tag
        assert row['capture']['state'] == dict(ordinary['state'], next=1), tag
        for mode in ('empty', 'builtin', 'preamble', 'capture', 'ordinary'):
            stock = report['cpython'][tag][mode if mode in ('builtin', 'preamble') else 'empty']
            result = row[mode]['result']
            state = row[mode]['state']
            assert state['writes'] == 0 and state['next'] == (mode == 'capture'), tag
            # A captured miss is resolved before argument preparation or invocation.
            reached_helper = tag in {'while-break-finally.py:11', 'while-continue-finally.py:14'}
            expected_receipts = ['___assertEqual'] if reached_helper and mode != 'capture' else []
            if mode != 'ordinary':
                assert row[mode]['receipts'] == expected_receipts, (tag, mode)
            if tag.endswith('_fault'):
                assert state['globals'] == dict(stock['globals'], marker=None), tag
                assert 'scalarProfile' in result or 'unsupported' in result, (tag, mode, result)
                continue
            assert state['globals'] == stock['globals'], (tag, mode, state, stock)
            if stock['error'] is None:
                assert result == 'Except.ok ()' or result.endswith('.Completion.normal'), (tag, mode, result)
            elif stock['error'][0] == 'ProbeCutoff':
                assert result == 'ready' if mode == 'ordinary' else 'tupleForFuelExhausted' in result, (tag, mode, result)
            else:
                kind, message = stock['error']
                assert kind == 'NameError' and f'nameError "{message.split(chr(39))[1]}"' in result, (tag, mode, result)
        if tag == 'cleanup_before_break':
            cutoffs = [(i, row['prefixes'][i], obs) for i, obs in enumerate(row['cutoffs'])
                       if 'tupleForFuelExhausted' in obs['result']]
            assert cutoffs and all(ordinary['state'] == obs['state'] for _, ordinary, obs in cutoffs)
            assert any(obs['state']['globals'] == dict(chk=[955], marker=[ord(c) for c in 'seen'], tail=None)
                       for _, _, obs in cutoffs)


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
    print(f'{len(report["lean"])} reached cases; {len(report["hashes"])} physical prefix hashes')


if __name__ == '__main__':
    main()
