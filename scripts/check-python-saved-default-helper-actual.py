#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the bounded saved-default actual of an explicitly selected equality helper."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
TUPLE_CONTROL = runpy.run_path(str(ROOT / 'scripts/check-python-literal-default-tuple-lambda.py'))
REPLAY, EMIT = (TUPLE_CONTROL[name] for name in ('REPLAY', 'EMIT'))
LEAN = TUPLE_CONTROL['LEAN'].split('private def summarizeTupleLambda', 1)[0] + r'''
open Core.Module.SeededCall (Namespace)

private def supplied (profile : String) : Namespace :=
  match profile with
  | "empty" => .empty
  | "other" => ⟨[], [("eq", .helper .assertIs)]⟩
  | "preamble" => ⟨[("eq", .helper .assertEqual)], []⟩
  | _ => ⟨[], [("eq", .helper .assertEqual), ("___assertEqual", .helper .assertEqual)]⟩

private def summarizeHelper (tag profile : String) (source : Source.Module) : IO Unit := do
  let data ← match compile source with
  | .error failure => pure (Json.mkObj [("compiler", toJson (reprStr failure))])
  | .ok compiled => do
    let (_, heap) := Core.Closure.Heap.empty.allocate (.int 37)
    let space := supplied profile
    let initial := State.ready (Seeded.callbackSession space heap) compiled.instructions
    let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
    let (events, .finished ordinary complete) := runPrefix compiled.table 512 initial |
      throw (IO.userError "out of fuel")
    let seeded := if profile == "frame" then
        let (builtins, reached) := heap.allocate (.namespaceDictionaryData [])
        Seeded.runWithFrameBuiltins space compiled reached ⟨builtins.address⟩
      else Seeded.run space compiled heap (if profile == "cutoff" then 2 else 128)
    let names := ["eq", "x", "marker", "kept", "tail", "f1", "f2", "prior"]
    let receipts := seeded.calls.map fun step =>
      Json.arr #[toJson step.callee, toJson (reprStr step.observation.result), toJson step.observation.caught.isSome]
    pure (Json.mkObj [
      ("ordinary", toJson (reprStr complete)), ("seeded", toJson (reprStr seeded.completion)),
      ("entries", toJson (events.filterMap fun | .enter (.function fn) => some fn.code.key | _ => none)),
      ("receipts", toJson receipts), ("ordinary_heap", viewHeap ordinary.heap), ("seeded_heap", viewHeap seeded.heap),
      ("ordinary_globals", Json.mkObj (names.filterMap fun n => (ordinary.globals n).map fun v => (n, viewValue v))),
      ("seeded_globals", Json.mkObj (names.filterMap fun n => (seeded.residual.lookupGlobal n).map fun v => (n, toJson (reprStr v)))),
      ("finite_count", toJson (projectedCalls compiled.table rows 512 initial))])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''


def cpython(label, profile, text, helpers):
    equal, other = helpers['___assertEqual'], helpers['___assertIs']
    env = {'__builtins__': {}}
    if profile != 'empty':
        if profile == 'preamble':
            env['eq'] = equal
        else:
            env['__builtins__']['eq'] = other if profile == 'other' else equal
        env['__builtins__']['___assertEqual'] = equal
    events = []

    def trace(frame, event, detail):
        if event == 'call':
            if frame.f_code is equal.__code__:
                events.append('equal')
            elif frame.f_code is other.__code__:
                events.append('other')
            elif frame.f_code.co_filename == label and frame.f_code.co_name in ('<lambda>', 'note', 'relay'):
                events.append(frame.f_code.co_name)
        return trace

    sys.settrace(trace)
    try:
        exec(compile(text, label, 'exec', dont_inherit=True, optimize=0), env)
    except (NameError, TypeError, AssertionError) as exc:
        completion = [type(exc).__name__, *exc.args]
    else:
        completion = None
    finally:
        sys.settrace(None)
    return dict(completion=completion, events=events, marker=env.get('marker'),
                tail=env.get('tail'), f2='f2' in env)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](
        args.upstream, names=('___assertEqual', '___assertIs'))
    fixture = args.upstream / 'tests/python/programs/original/lambda-py/python-reference/functions/lambda_defaults.py'
    raw = fixture.read_bytes()
    digest = TUPLE_CONTROL['PINS'][fixture.name]
    assert hashlib.sha256(raw).hexdigest() == digest
    lines = raw.splitlines(keepends=True)
    prefix, tuple_prefix = (b''.join(lines[:n]) for n in (8, 10))
    assert hashlib.sha256(prefix).hexdigest() == 'c8779cbc09ba41ff8bf41b8db48cacdfde01f285d22452f52235c1396b72e54d'
    assert hashlib.sha256(tuple_prefix).hexdigest() == 'b726b505a2bcce6d0acf7075a8c68532d259407e450a51b9e14471c2c13569cf'
    single = 'f1=lambda a=11:a\n'
    change = ('marker=0\ndef note(a=11):\n global eq, marker\n marker=a\n eq=42\n return a\n')
    fail = ('marker=0\ndef note(a=11):\n global marker\n marker=a\n return missing\n')
    bad = ('def relay(v): return v\nx=relay(3 / 2)\nmarker=0\ndef note(a=11):\n global marker\n marker=a\n return x+1\n')
    cases = {
        'exact': ('builtin', prefix.decode()),
        'exact_empty': ('empty', prefix.decode()),
        'tuple_expected': ('builtin', tuple_prefix.decode()),
        'omission': ('builtin', single + 'eq(f1(),11)\ntail=9\n'),
        'override': ('preamble', single + 'eq(f1(22),22)\ntail=9\n'),
        'aliased': ('builtin', single + 'prior=f1\nf1=lambda a=33:a\neq(prior(),11)\neq(f1(),33)\n'),
        'outer_missing': ('empty', 'eq(missing(unknown),11)\n'),
        'inner_missing': ('builtin', 'eq(missing(),11)\n'),
        'callee_before_actual': ('builtin', 'eq(missing(unknown),11)\n'),
        'actual_missing': ('builtin', single + 'eq(f1(unknown),11)\n'),
        'arity': ('builtin', 'f1=lambda a,b=11:a\neq(f1(),11)\ntail=9\n'),
        'unequal': ('builtin', single + 'eq(f1(),22)\ntail=9\n'),
        'changed_target': ('builtin', change + 'eq(note(),11)\ntail=9\n'),
        'allocated': ('builtin', 'def note(a=11):\n def remember(): return a\n return a\neq(note(),11)\n'),
        'inner_error': ('preamble', fail + 'eq(note(),11)\ntail=9\n'),
        'inner_fault': ('builtin', bad + 'eq(note(),11)\ntail=9\n'),
        'cutoff': ('cutoff', fail + 'eq(note(),11)\ntail=9\n'),
        'scalar_shadow': ('builtin', single + 'eq=42\neq(f1(),11)\n'),
        'other_helper': ('other', single + 'eq(f1(),11)\n'),
        'frame': ('frame', single + 'eq(f1(),11)\n'),
        'live_operand_refused': ('builtin', single + 'kept=22\neq(f1(kept),22)\n'),
        'two_actuals_refused': ('builtin', 'f1=lambda a,b=11:a\neq(f1(22,33),22)\n'),
        'result_binding_refused': ('builtin', single + 'x=eq(f1(),11)\ntail=9\n'),
        'live_expected_refused': ('builtin', single + 'kept=11\neq(f1(),kept)\n'),
    }
    fixtures = []
    for index, (tag, (profile, text)) in enumerate(cases.items()):
        _, marker, code = EMIT(ast.parse(text), text).partition('public def pythonSource')
        assert marker
        fixtures.append(f'section\nopen Source\nprivate def src{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarizeHelper "{tag}" "{profile}" src{index}\nend\n')
    finite = 'Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs'
    preamble = REPLAY['PREAMBLE'].replace('module\n', f'module\nimport {finite}\nmeta import {finite}\n', 1)
    model = REPLAY['run_batch'](ROOT, preamble + LEAN, fixtures)
    stock = {tag: cpython(tag, *case, helpers) for tag, case in cases.items()}
    for tag, row in model.items():
        assert 'compiler' not in row and row['finite_count'] is not None, (tag, row)
        assert len(row['entries']) == sum(item in ('<lambda>', 'note', 'relay') for item in stock[tag]['events']), (tag, row)
        assert row['ordinary_heap']['cells'][0] == row['seeded_heap']['cells'][0] == 37, (tag, row)
        assert not row['seeded_heap']['writes'] and not any(receipt[2] for receipt in row['receipts']), (tag, row)
        if tag not in ('frame', 'allocated', 'tuple_expected'):
            assert row['seeded_heap']['cells'] == [37], (tag, row)
        if tag not in ('tuple_expected', 'allocated'):
            assert row['ordinary_heap']['cells'] == [37], (tag, row)
    completed = {
        'exact': [('f1',11),('___assertEqual',None),('f1',22),('___assertEqual',None)],
        'omission': [('f1',11),('eq',None)], 'override': [('f1',22),('eq',None)],
        'aliased': [('prior',11),('eq',None),('f1',33),('eq',None)],
        'changed_target': [('note',11),('eq',None)], 'allocated': [('note',11),('eq',None)],
    }
    for tag, receipts in completed.items():
        row = model[tag]
        assert row['ordinary'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()' and stock[tag]['completion'] is None
        for (name, result, _), (expected, value) in zip(row['receipts'], receipts, strict=True):
            assert name == expected and result.endswith('.Value.none)' if value is None else f'.Value.int {value})'), (tag, row)
    assert model['aliased']['entries'] == [0,1] and model['exact']['entries'] == [0,0]
    assert 'f2' in model['exact']['seeded_globals'] and stock['exact']['f2']
    tuple_boundary = model['tuple_expected']
    assert tuple_boundary['entries'] == [0,0,1] and tuple_boundary['ordinary_heap']['cells'] == [37,[11,2,3]]
    assert tuple_boundary['ordinary'].endswith('.Completion.normal')
    assert tuple_boundary['seeded'] == 'Except.ok ()' and tuple_boundary['seeded_heap'] == tuple_boundary['ordinary_heap']
    assert [receipt[0] for receipt in tuple_boundary['receipts']] == ['f1','___assertEqual','f1','___assertEqual','f2','___assertEqual']
    assert '.Value.tupleObject' in tuple_boundary['receipts'][-2][1] and tuple_boundary['receipts'][-1][1].endswith('.Value.none)')
    assert 'f2' in tuple_boundary['seeded_globals'] and stock['tuple_expected']['completion'] is None
    allocated = model['allocated']
    assert allocated['ordinary_heap'] == allocated['seeded_heap']
    assert len(allocated['ordinary_heap']['cells']) == 3 and allocated['ordinary_heap']['cells'][1] == 11
    assert '.Value.closureTupleData' in allocated['ordinary_heap']['cells'][2]
    changed = model['changed_target']
    assert changed['ordinary_globals']['eq'] == 42 and changed['seeded_globals']['eq'].endswith('.Value.int 42')
    for tag, name in {'exact_empty': '___assertEqual', 'outer_missing': 'eq', 'inner_missing': 'missing',
                      'callee_before_actual': 'missing', 'actual_missing': 'unknown', 'inner_error': 'missing'}.items():
        row = model[tag]
        error = f'.RuntimeError.nameError "{name}"'
        assert row['ordinary'].endswith(error + ')') and row['seeded'].endswith(error + ')))'), (tag, row)
        assert stock[tag]['completion'] == ['NameError', f"name '{name}' is not defined"]
        assert len(row['receipts']) == (0 if tag in ('exact_empty','outer_missing') else 1) and not any(receipt[0] == 'eq' for receipt in row['receipts'])
    arity, unequal = model['arity'], model['unequal']
    assert arity['seeded'].endswith('.RuntimeError.positionalArity 1 0)))') and stock['arity']['completion'][0] == 'TypeError'
    assert [receipt[0] for receipt in arity['receipts']] == ['f1'] and 'tail' not in arity['seeded_globals']
    assert stock['unequal']['completion'] == ['AssertionError', (11,22)] and unequal['seeded'].endswith('.AssertionArgument.integerPair 11 22)))')
    assert [receipt[0] for receipt in unequal['receipts']] == ['f1', 'eq']
    fault = model['inner_fault']
    assert '.Completion.executorFault' in fault['ordinary'] and '.ModuleFailure.directCallFault' in fault['seeded'], fault
    assert [receipt[0] for receipt in fault['receipts']] == ['relay'] and stock['inner_fault']['completion'][0] == 'AssertionError'
    assert model['cutoff']['seeded'].endswith('.ModuleFailure.directCallFuelExhausted)') and model['cutoff']['receipts'] == []
    for tag in ('changed_target', 'inner_error', 'inner_fault', 'cutoff'):
        row = model[tag]
        assert row['ordinary_globals']['marker'] == stock[tag]['marker'] == 11 and row['seeded_globals']['marker'].endswith('.Value.int 11'), (tag, row)
    for tag in ('scalar_shadow','other_helper','frame','live_operand_refused','two_actuals_refused',
                'result_binding_refused','live_expected_refused'):
        row = model[tag]
        assert row['seeded'].endswith('.ModuleFailure.unsupported)') and row['receipts'][0][0] == 'f1'
        assert len(row['receipts']) == 1 and 'x' not in row['seeded_globals']
    args.output.write_text(json.dumps(dict(pin=digest, cpython=stock, model=model), indent=2) + '\n')
    print(f'{len(cases)} saved-default helper actual differential, priority, projection and refusal controls passed')


if __name__ == '__main__':
    main()
