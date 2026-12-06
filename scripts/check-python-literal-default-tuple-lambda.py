#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check local tuple-returning lambda publication and existing default-call routes."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-literal-default-lambda.py'))
REPLAY = PEER['REPLAY']
EMIT = PEER['EMIT']
PINS = PEER['PINS']
LEAN = r'''
open Core.Closure.Finite (HeapTable)
open Core.Closure.Finite.Executor (CodeRows)

private def viewElement : Core.Module.TupleDispatch.Element → Json
  | .int value => toJson value
  | .bool value => toJson value
  | .none => Json.null
  | .intTuple address values => Json.mkObj [("address", toJson address), ("items", toJson values)]
  | value => toJson (reprStr value)

private def viewValue : Core.Closure.Value → Json
  | .tupleObject object => Json.mkObj [("address", toJson object.address), ("items", toJson (object.contents.map viewElement))]
  | .tuple items => toJson (items.map viewElement)
  | .int value => toJson value
  | .function fn => Json.mkObj [("code", toJson fn.code.key), ("descriptor", toJson (reprStr fn))]
  | value => toJson (reprStr value)

private def viewHeap (heap : Core.Closure.Heap) : Json :=
  Json.mkObj [("cells", toJson ((List.range heap.next).map fun address => (heap.contents address).map viewValue)),
    ("writes", toJson (heap.globalWrites.map fun (name, value) => (name, viewValue value)))]

private def finiteHeap (heap : Core.Closure.Heap) : HeapTable :=
  let table := (List.range heap.next).foldl (fun (current : HeapTable) address =>
    match heap.contents address with
    | some value => (current.write ⟨address⟩ value).getD current
    | none => current) (HeapTable.empty.reserve heap.next)
  { table with globalWrites := heap.globalWrites }

private def viewEvent : Core.Closure.Executor.Event → Json
  | .enter value => toJson ("enter", viewValue value)
  | .resume result => toJson ("resume", reprStr result)
  | .complete result => toJson ("complete", reprStr result)
  | .fault fault => toJson ("fault", reprStr fault)

private def projectCall (table : Core.Closure.Executor.CodeTable) (rows : CodeRows)
    (invocation : Core.Module.Functions.Invocation) : Option Core.Module.Functions.Invocation := do
  let .running heap frame body stack := invocation.state | none
  let finite := finiteHeap heap
  guard (viewHeap finite.project == viewHeap heap)
  let (events, ordinary) := invocation.runPrefix table 128
  let (otherEvents, outcome) := Core.Closure.Finite.Executor.runPrefixWith rows invocation.globals
    invocation.classBuilder 128 (.running ⟨finite, frame⟩ body stack)
  guard (events.map viewEvent == otherEvents.map viewEvent)
  match ordinary.state, outcome with
  | .finished reached result, .finished projected other =>
    guard (viewHeap reached == viewHeap projected.project && reprStr result == reprStr other)
  | .faulted reached _ fault, .faulted projected _ other =>
    guard (viewHeap reached == viewHeap projected.project && fault == other)
  | _, _ => none
  return ordinary

private def projectedCalls {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable) (rows : CodeRows) :
    Nat → State scope → Option Nat
  | 0, _ => none
  | _ + 1, .finished _ _ => some 0
  | fuel + 1, .calling invocation tail => do
    let reached ← projectCall table rows invocation
    (projectedCalls table rows fuel (advance table (.calling reached tail)).2).map (· + 1)
  | fuel + 1, state => projectedCalls table rows fuel (advance table state).2

private def summarizeTupleLambda (tag : String) (source : Source.Module) : IO Unit := do
  let data ← match compile source with
  | .error failure => pure (Json.mkObj [("compiler", toJson (reprStr failure))])
  | .ok compiled => do
    let (_, start) := Core.Closure.Heap.empty.allocate (.int 37)
    let initial := State.ready (Seeded.callbackSession .empty start) compiled.instructions
    let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
    let (events, .finished ordinary status) := runPrefix compiled.table 256 initial |
      throw (IO.userError "out of fuel")
    let seeded := Seeded.run .empty compiled start
    let names := ["f2", "f", "old", "x", "tail", "kept"]
    let expectedCalls := compiled.instructions.filter (fun | .call .. => true | _ => false)
    let receipts := seeded.calls.map fun event =>
      let observed := event.observation
      let data := match observed.result with
        | .ok (.tupleObject object) => viewValue (.tupleObject object)
        | result => toJson (reprStr result)
      Json.arr #[toJson event.callee, data, toJson observed.caught.isSome]
    pure (Json.mkObj [
      ("ordinary", toJson (reprStr status)), ("seeded", toJson (reprStr seeded.completion)),
      ("entries", toJson (events.filterMap fun | .enter (.function fn) => some fn.code.key | _ => none)),
      ("returned", toJson (events.filterMap fun | .complete (.ok value) => some (viewValue value) | _ => none)),
      ("receipts", toJson receipts), ("paths", toJson (compiled.linked.map (·.path))),
      ("ordinary_heap", viewHeap ordinary.heap), ("seeded_heap", viewHeap seeded.heap),
      ("ordinary_globals", Json.mkObj (names.filterMap fun name => (ordinary.globals name).map fun value => (name, viewValue value))),
      ("seeded_globals", Json.mkObj (names.filterMap fun name => (seeded.residual.lookupGlobal name).map fun value => (name, toJson (reprStr value)))),
      ("finite_count", toJson (projectedCalls compiled.table rows 256 initial)), ("compiled_calls", toJson expectedCalls.length)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''


def cpython(label, source):
    def view(value):
        if callable(value):
            return dict(line=value.__code__.co_firstlineno, defaults=value.__defaults__, captures=value.__code__.co_freevars)
        if isinstance(value, tuple):
            return [view(item) for item in value]
        return value

    env, entries, returned, effects = {'__builtins__': {}}, [], [], []

    def trace(frame, event, value):
        if frame.f_code.co_filename == label:
            if frame.f_code.co_name == '<lambda>':
                if event == 'call':
                    entries.append((frame.f_code.co_firstlineno, {name: view(item) for name, item in frame.f_locals.items()}))
                elif event == 'return':
                    returned.append(value)  # Keep the actual objects alive to check freshness.
            elif frame.f_code.co_name == 'note' and event == 'call':
                effects.append(frame.f_locals['n'])
        return trace

    sys.settrace(trace)
    try:
        exec(compile(source, label, 'exec', dont_inherit=True), env)
    except (NameError, TypeError) as exc:
        status = [type(exc).__name__, str(exc)]
    else:
        status = None
    finally:
        sys.settrace(None)
    assert len({id(value) for value in returned}) == len(returned)
    return dict(completion=status, entries=entries, returned=[view(value) for value in returned], effects=effects,
                globals={name: view(obj) for name, obj in env.items() if name != '__builtins__'})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    fixture = args.upstream / 'tests/python/programs/original/lambda-py/python-reference/functions/lambda_defaults.py'
    raw = fixture.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == PINS[fixture.name]
    exact = raw.splitlines(keepends=True)
    line = exact[7].decode()
    calls = 'f2(11)\nf2(11)\nf2(11, 22)\nf2(11, 22, 33)\n'
    cases = {
        'exact_8': b''.join(exact[:8]).decode(),
        'publish': 'kept=9\n' + line + 'old=f2\ntail=10\n',
        'fill_override': line + calls + 'tail=9\n',
        'reordered': 'f=lambda a,b=4,c=5,/: (c,a,b)\nold=f\nf=lambda a,b=7,c=8: (b,a,b)\nold(1)\nf(1)\nold(2,3,4)\nf(2,3,4)\n',
        'one_two': 'f=lambda a=7: (a,)\nf()\nf=lambda a,b=4: (b,a)\nf(9)\n',
        'few': line + 'f2(11)\nf2()\ntail=9\n',
        'many': line + 'f2(11)\nf2(11,22,33,44)\ntail=9\n',
        'priority': line + 'f2(11)\nf2(11,22,33,missing)\ntail=9\n',
        'fault': line + 'f2(11)\nf2(11,f2)\ntail=9\n',
        'bind_refusal': line + 'f2(11)\nx=f2(22)\ntail=9\n',
    }
    refused = {
        'empty': 'f=lambda a=7: ()\n',
        'wide': 'f=lambda a=7: (a,a,a,a)\n',
        'global': 'kept=9\nf=lambda a=7: (a,kept)\n',
        'literal': 'f=lambda a=7: (a,3)\n',
        'expression': 'f=lambda a=7: (a,a+1)\n',
        'nested': 'f=lambda a=7: (a,(a,))\n',
        'collector': 'f=lambda a=7,*xs: (a,xs)\n',
        'keyword_only': 'f=lambda *,a=7: (a,)\n',
        'effectful': ('kept=0\ndef note(n):\n global kept\n kept=kept*10+n\n return n\n'
                      'f=lambda a=note(2),b=note(3): (a,b)\n'),
        'bad_default': 'f=37\nf=lambda a=missing: (a,)\n',
        'three_defaults': 'f=lambda a=1,b=2,c=3: (a,b,c)\n',
    }
    cases.update(refused)
    snippets = []
    for index, (label, text) in enumerate(cases.items()):
        _, marker, code = EMIT(ast.parse(text), text).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarizeTupleLambda "{label}" src{index}\nend\n')
    finite = 'Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs'
    preamble = REPLAY['PREAMBLE'].replace('module\n', f'module\nimport {finite}\nmeta import {finite}\n', 1)
    models = REPLAY['run_batch'](ROOT, preamble + LEAN, snippets)
    stock = {label: cpython(label, text) for label, text in cases.items()}
    assert stock['effectful']['effects'] == [2, 3] and stock['effectful']['globals']['kept'] == 23
    assert stock['bad_default']['globals']['f'] == 37 and stock['bad_default']['completion'][0] == 'NameError'
    for name in refused:
        assert models[name]['compiler'].endswith('.Error.parameterProfile))'), (name, models[name])
    returns = {
        'fill_override': [[11,2,3],[11,2,3],[11,22,3],[11,22,33]],
        'reordered': [[5,1,4],[7,1,7],[4,2,3],[3,2,3]],
        'one_two': [[7],[4,9]],
        'few': [[11,2,3]], 'many': [[11,2,3]], 'priority': [[11,2,3]],
        'bind_refusal': [[11,2,3],[22,2,3]], 'fault': [[11,2,3]],
    }
    for name in cases.keys() - refused.keys():
        row, cp = models[name], stock[name]
        assert 'compiler' not in row, (name, row)
        assert row['finite_count'] == (1 if name == 'exact_8' else row['compiled_calls']), (name, row)
        expected = returns.get(name, [])
        assert row['returned'] == [dict(address=i, items=items) for i, items in enumerate(expected, 1)], (name, row)
        assert (cp['returned'][:1] if name == 'fault' else cp['returned']) == expected, (name, cp)
        assert row['ordinary_heap'] == dict(cells=[37] + expected, writes=[]), (name, row)
        seed_returns = expected[:1] if name == 'bind_refusal' else expected
        assert row['seeded_heap'] == dict(cells=[37] + seed_returns, writes=[]), (name, row)
        assert [receipt[1] for receipt in row['receipts'] if isinstance(receipt[1], dict)] == [
            dict(address=i, items=items) for i, items in enumerate(seed_returns, 1)], (name, row)
        assert not any(receipt[2] for receipt in row['receipts']), (name, row)
        assert len(row['entries']) == len(cp['entries']), (name, row, cp)
    exact_row = models['exact_8']
    assert stock['exact_8']['completion'][0] == 'NameError' and 'f2' not in stock['exact_8']['globals']
    assert exact_row['ordinary'].endswith('.RuntimeError.nameError "___assertEqual")')
    assert exact_row['seeded'].endswith('.RuntimeError.nameError "___assertEqual")))')
    assert 'f2' not in exact_row['ordinary_globals'] and 'f2' not in exact_row['seeded_globals'] and exact_row['receipts'] == []
    publication = models['publish']
    assert publication['paths'] == [[0]] and publication['entries'] == publication['receipts'] == []
    assert publication['ordinary_globals']['f2'] == publication['ordinary_globals']['old']
    assert publication['seeded_globals']['f2'] == publication['seeded_globals']['old']
    assert publication['ordinary_globals']['kept'] == 9 and publication['ordinary_globals']['tail'] == 10
    assert publication['ordinary_globals']['f2']['code'] == 0 and 'captures := #v[], closureTuple := none' in publication['ordinary_globals']['f2']['descriptor']
    for name, entries in {'fill_override': [0,0,0,0], 'reordered': [0,1,0,1], 'one_two': [0,1], 'publish': []}.items():
        row = models[name]
        assert row['entries'] == entries and row['ordinary'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()'
    for name, cause in {'few': 'positionalArity 1 0', 'many': 'positionalArity 3 4',
                        'priority': 'nameError "missing"'}.items():
        row = models[name]
        assert row['ordinary'].endswith('.RuntimeError.' + cause + ')'), (name, row)
        assert row['seeded'].endswith('.RuntimeError.' + cause + ')))') and row['receipts'][-1][1].endswith('.RuntimeError.' + cause + ')))')
        assert 'tail' not in row['seeded_globals'] and 'tail' not in row['ordinary_globals']
        assert stock[name]['completion'][0] == ('NameError' if name == 'priority' else 'TypeError')
    for name in ('bind_refusal', 'fault'):
        row = models[name]
        assert row['seeded'].endswith('.ModuleFailure.unsupported)') and row['receipts'][-1][1].endswith('.Failure.unsupported)')
        assert 'x' not in row['seeded_globals'] and 'tail' not in row['seeded_globals']
    assert models['bind_refusal']['ordinary_globals']['x'] == dict(address=2, items=[22,2,3])
    assert models['fault']['ordinary'].endswith('.Fault.unsupportedTupleElement)')
    assert 'tail' not in models['fault']['ordinary_globals'] and stock['fault']['completion'] is None
    args.output.write_text(json.dumps(dict(pin=PINS[fixture.name], cpython=stock, model=models), indent=2) + '\n')
    print(f'{len(cases)} literal-default tuple lambda differential, publication, projection and refusal controls passed')


if __name__ == '__main__':
    main()
