#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check bounded module lambda default publication and existing call routes."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT / 'scripts/replay-python-legacy.py'))
EMIT = runpy.run_path(str(ROOT / 'tools/python-source/source_ast.py'))['emit']
PINS = {
    'lambda_defaults.py': 'c2aa209100a8ae099b184ec029e945af540ba89cd30def7acdae1502f2e40849',
    'lambda_stararg.py': 'db8b70511639ed4d9137cb37adbe5fdf0b4e5db6f4f0950cbb00e52c3cfc0a65',
}
PREFIX = '94dff5ae7ebcc6b456a8acadce745ef28ed6a2ad24955cfcafc502f76c36b58c'

LEAN = r'''
open Core.Closure.Finite.Executor (CodeRows)

private def heapState (heap : Core.Closure.Heap) := (heap.next, (heap.contents 0).map reprStr)

private def eventView : Core.Closure.Executor.Event → String
  | .enter value => "enter " ++ reprStr (Seeded.seededValue value)
  | .resume result => "resume " ++ reprStr (result.map Seeded.seededValue)
  | .complete result => "complete " ++ reprStr (result.map Seeded.seededValue)
  | .fault failure => "fault " ++ reprStr failure

private def projectInvocation (table : Core.Closure.Executor.CodeTable) (rows : CodeRows)
    (invocation : Core.Module.Functions.Invocation) : Option Core.Module.Functions.Invocation := do
  let .running initial frame body stack := invocation.state | none
  let heap := (Core.Closure.Finite.HeapTable.empty.reserve 1).bind ⟨0⟩ (.int 37) (by decide)
  guard (heapState initial == heapState heap.project)
  let (events, ordinary) := invocation.runPrefix table 128
  let (otherEvents, finite) := Core.Closure.Finite.Executor.runPrefixWith rows invocation.globals
    invocation.classBuilder 128 (.running ⟨heap, frame⟩ body stack)
  let .finished reached result := ordinary.state | none
  let .finished projected other := finite | none
  guard (events.map eventView == otherEvents.map eventView &&
    reprStr result == reprStr other && heapState reached == heapState projected.project)
  return ordinary

private def countProjected {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (rows : CodeRows) : Nat → State scope → Option Nat
  | 0, _ => none
  | _ + 1, .finished _ _ => some 0
  | fuel + 1, .calling invocation rest => do
    let reached ← projectInvocation table rows invocation
    (countProjected table rows fuel (advance table (.calling reached rest)).2).map (· + 1)
  | fuel + 1, .callingAssertion invocation condition rest => do
    let reached ← projectInvocation table rows invocation
    (countProjected table rows fuel (advance table (.callingAssertion reached condition rest)).2).map (· + 1)
  | fuel + 1, state => countProjected table rows fuel (advance table state).2

private def summarizeLambda (name : String) (source : Source.Module) : IO Unit := do
  let data ← match compile source with
  | .error failure => pure (Json.mkObj [("refused", toJson (reprStr failure))])
  | .ok compiled => do
    let (_, heap) := Core.Closure.Heap.empty.allocate (.int 37)
    let initial := State.ready (Seeded.callbackSession .empty heap) compiled.instructions
    let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
    let (events, .finished session completion) := runPrefix compiled.table 256 initial |
      throw (IO.userError "did not finish")
    let seeded := Seeded.run .empty compiled heap
    let names := ["f1", "f", "old", "first", "last", "x", "tail"]
    let bindings := names.filterMap fun key => (session.globals key).map fun value => (key, reprStr (Seeded.seededValue value))
    let seen := names.filterMap fun key => (seeded.residual.lookupGlobal key).map fun value => (key, reprStr value)
    pure <| Json.mkObj [
      ("completion", toJson (reprStr completion)), ("seeded", toJson (reprStr seeded.completion)),
      ("bindings", toJson bindings), ("seeded_bindings", toJson seen),
      ("paths", toJson (compiled.linked.map (·.path))),
      ("entries", toJson (events.filterMap fun | .enter (.function fn) => some fn.code.key | _ => none)),
      ("returns", toJson (events.filterMap fun | .complete (.ok value) => some (reprStr (Seeded.seededValue value)) | _ => none)),
      ("calls", toJson (seeded.calls.map fun event => (event.callee, reprStr event.observation.result, event.observation.caught.isSome))),
      ("heap", toJson (heapState session.heap)), ("seeded_heap", toJson (heapState seeded.heap)),
      ("finite_count", toJson (countProjected compiled.table rows 256 initial))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson name), ("data", data)]).compress)
'''


def cpython(label, source):
    env, entries, returns, effects = {'__builtins__': {}}, [], [], []

    def trace(frame, event, detail):
        if frame.f_code.co_filename == label and frame.f_code.co_name == 'note' and event == 'call':
            effects.append(frame.f_locals['a'])
        if frame.f_code.co_filename == label and frame.f_code.co_name == '<lambda>':
            if event == 'call':
                entries.append((frame.f_code.co_firstlineno, frame.f_locals.copy()))
            if event == 'return':
                returns.append(detail)
        return trace

    sys.settrace(trace)
    try:
        exec(compile(source, label, 'exec', dont_inherit=True), env)
    except (AssertionError, NameError, TypeError) as error:
        status = [type(error).__name__, str(error)]
    else:
        status = None
    finally:
        sys.settrace(None)
    bindings = {name: {'line': obj.__code__.co_firstlineno, 'name': obj.__code__.co_name,
                       'defaults': obj.__defaults__, 'local_names': obj.__code__.co_varnames,
                       'captures': obj.__code__.co_freevars} if callable(obj) else obj
                for name, obj in env.items() if name != '__builtins__'}
    return dict(completion=status, entered=entries, returned=returns, bindings=bindings, effects=effects)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    cases = {}
    for name, digest in PINS.items():
        raw = (args.upstream / 'tests/python/programs/original/lambda-py/python-reference/functions' / name).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest
        prefix = b''.join(raw.splitlines(keepends=True)[:2])
        assert hashlib.sha256(prefix).hexdigest() == PREFIX
        cases[name] = prefix.decode()
    simple = 'f = lambda a=11: a\n'
    cases.update(alias='f = lambda a=7: a\nold = f\nf = lambda a=8: a\nold()\nf()\nold(22)\nf(0)\ntail = 9\n',
                 ordered='first = lambda a,b=4,c=5,/: b\nlast = lambda a,b=4,c=5,/: c\nfirst(1)\nlast(1)\nfirst(1,0)\nlast(1,0,8)\n',
                 few='f = lambda a,b=4: a\nf()\ntail = 9\n', many=simple+'f(1,2)\ntail = 9\n',
                 actual_priority=simple+'f(1, missing)\ntail = 9\n', lookup_priority=simple+'missing(missing_actual)\n',
                 bind=simple+'x = f()\ntail = 9\n', assert_none=simple+'assert f() is None\ntail = 9\n',
                 bool_override=simple+'f(True)\ntail = 9\n', fixed='f = lambda a: a\nf(7)\n')
    refused = dict(live='a=8\nf = lambda x=a: x\n', arithmetic='f = lambda a=1+2: a\n',
                   bool='f = lambda a=True: a\n', unary='f = lambda a=-1: a\n',
                   keyword_only='f = lambda *, a=4: a\n', collector='f = lambda a=5,*more: a\n',
                   dict_collector='f = lambda a=5,**more: a\n', three_defaults='f = lambda a=1,b=2,c=3: a\n',
                   too_wide='f = lambda a,b,c,d,e,g,h,i,j=9: j\n',
                   return_global='g=2\nf = lambda a=7: g\n', return_arithmetic='f = lambda a=7: a+1\n',
                   returns_closure='f = lambda a=7: lambda: a\n',
                   effects=('seen=0\ndef note(a):\n global seen\n seen=seen*10+a\n return a\n'
                            'f = lambda a=note(5), b=note(6): a\n'),
                   failed_default='f=37\nf = lambda a=missing: a\n')
    cases.update(refused)
    snippets = []
    for index, (label, source) in enumerate(cases.items()):
        _, marker, code = EMIT(ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarizeLambda "{label}" src{index}\nend\n')
    finite = 'Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs'
    lean = REPLAY['PREAMBLE'].replace('module\n', f'module\nimport {finite}\nmeta import {finite}\n', 1) + LEAN
    models = REPLAY['run_batch'](ROOT, lean, snippets)
    peers = {label: cpython(label, source) for label, source in cases.items()}
    assert peers['effects']['bindings']['seen'] == 56 and peers['effects']['effects'] == [5, 6]
    assert peers['effects']['entered'] == []
    assert peers['failed_default']['completion'][0] == 'NameError' and peers['failed_default']['bindings']['f'] == 37
    for name in refused:
        assert models[name]['refused'].endswith('.Error.parameterProfile))'), (name, models[name])
    expected_returns = {'alias': [7, 8, 22, 0], 'ordered': [4, 5, 0, 8],
                        'bind': [11], 'assert_none': [11], 'bool_override': [True], 'fixed': [7]}
    for name, row in models.items():
        if name in refused:
            continue
        assert 'refused' not in row, (name, row)
        assert row['heap'] == row['seeded_heap'] and row['heap'][0] == 1 and row['heap'][1].endswith('.Value.int 37')
        assert row['finite_count'] == len(row['calls']), (name, row)
        assert len(row['entries']) == len(peers[name]['entered']), (name, row)
        assert peers[name]['returned'] == expected_returns.get(name, []), (name, peers[name])
        for value, returned in zip(expected_returns.get(name, []), row['returns'], strict=True):
            assert returned.endswith('.Value.bool true' if value is True else f'.Value.int {value}'), (name, row)
        if name in PINS:
            assert row['paths'] == [[0]] and row['entries'] == row['calls'] == []
            assert 'key := 0' in dict(row['bindings'])['f1'] and row['bindings'] == row['seeded_bindings']
            assert peers[name]['bindings']['f1']['defaults'] == (11,) and row['seeded'] == 'Except.ok ()'
    assert models['alias']['entries'] == [0, 1, 0, 1] and models['alias']['paths'] == [[0], [1]]
    assert peers['alias']['bindings']['old']['defaults'] == (7,)
    assert peers['alias']['bindings']['f']['defaults'] == (8,)
    assert peers['ordered']['bindings']['first']['defaults'] == (4, 5)
    assert peers['ordered']['bindings']['last']['defaults'] == (4, 5)
    for name, callees in {'alias': ['old','f','old','f'], 'ordered': ['first','last','first','last']}.items():
        row = models[name]
        assert row['seeded'] == 'Except.ok ()' and row['completion'].endswith('.Completion.normal'), (name, row)
        for (callee, (result, caught)), expected, value in zip(row['calls'], callees, expected_returns[name], strict=True):
            assert callee == expected and not caught and result.endswith(f'.Value.int {value})'), (name, row)
    for name, error in {'few': 'positionalArity 1 0', 'many': 'positionalArity 1 2',
                        'actual_priority': 'nameError "missing"', 'lookup_priority': 'nameError "missing"'}.items():
        row = models[name]
        assert row['completion'].endswith('.RuntimeError.' + error + ')'), (name, row)
        assert row['seeded'].endswith('.RuntimeError.' + error + ')))'), (name, row)
        assert len(row['calls']) == 1 and not row['calls'][0][1][1]
        assert row['calls'][0][1][0].endswith('.RuntimeError.' + error + ')))')
        assert 'tail' not in dict(row['bindings']) and 'tail' not in dict(row['seeded_bindings'])
        assert peers[name]['completion'][0] == ('TypeError' if name in ('few', 'many') else 'NameError')
        if name.endswith('_priority'):
            assert peers[name]['completion'][1] == "name 'missing' is not defined"
    for name in ('bind', 'assert_none', 'bool_override', 'fixed'):
        row = models[name]
        assert row['seeded'].endswith('.ModuleFailure.unsupported)') and dict(row['seeded_bindings']).keys().isdisjoint(('x','tail'))
        assert len(row['calls']) == 1 and row['calls'][0][1][0].endswith('.Failure.unsupported)')
    assert dict(models['bind']['bindings'])['x'].endswith('.Value.int 11')
    assert models['assert_none']['completion'].endswith('.Completion.assertionError')
    args.output.write_text(json.dumps(dict(pins=PINS, prefix=PREFIX, cpython=peers, model=models), indent=2) + '\n')
    print(f'{len(cases)} literal-default lambda publication, call, projection and refusal controls passed')


if __name__ == '__main__':
    main()
