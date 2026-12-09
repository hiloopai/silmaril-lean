#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""CPython 3.13.5 comparison for the linked exact tuple read profile."""

import argparse
import json
from pathlib import Path
import runpy
import sys
import tempfile
from textwrap import indent


SUPPORT = runpy.run_path(str(Path(__file__).with_name('check-python-sequence-index.py')))
STOCK = SUPPORT['STOCK']
LEAN = SUPPORT['LEAN'] + r'''
private def verifyLinkedIndex (source : Source.Module) (completion : Completion)
    (seededCompletion : Except Seeded.ModuleFailure Unit) (cells : List (Option Value))
    (bindings : Bindings) (calls : List (String × Result)) (invocations : Nat) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  let space := Namespace.empty
  let initial := State.ready (Seeded.callbackSession space .empty) compiled.instructions
  let (_, .finished reached actual) := runPrefix compiled.table 512 initial | return false
  let seeded := Seeded.run space compiled
  return actual == completion && countProjected compiled.table rows 512 initial == some invocations &&
    seeded.completion == seededCompletion && heapView reached.heap == cells && heapView seeded.heap == cells &&
    seeded.residual.builtins == space.builtins && seeded.calls.all (fun c => c.observation.caught.isNone) &&
    seeded.calls.map (fun call => (call.callee, call.observation.result)) == calls &&
    ["picked", "tail"].all (fun name => (reached.globals name).map Seeded.seededValue == bindings.lookup name &&
      seeded.residual.lookupGlobal name == bindings.lookup name)

private def directCollectorBoundary (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  let initial := State.ready (seed .empty) compiled.instructions
  let (_, .finished reached .normal) := runPrefix compiled.table 512 initial | return false
  let seeded := Seeded.run .empty compiled
  return countProjected compiled.table rows 512 initial == some 1 &&
    heapView reached.heap == [some (.returnedTuple [.int 4, .int 9])] &&
    (reached.globals "picked").map Seeded.seededValue == some (.int 9) &&
    seeded.completion == .error .unsupported && heapView seeded.heap == [] &&
    seeded.residual.lookupGlobal "picked" == none && seeded.residual.lookupGlobal "tail" == none &&
    seeded.calls.map (fun call => (call.callee, call.observation.result)) == [("collect", .error .unsupported)]

private def linkedIndexRefused (source : Source.Module) : Bool :=
  match compile source with
  | .error (.source (.functionBody .expressionShape)) => true
  | _ => false

open Core.Closure.Executor (readTupleIndex readSequenceIndex)

-- An address is not proof of materialization, including with a huge index.
#guard match readTupleIndex .empty (.tupleObject ⟨some 0, [.int 4]⟩) (.int (2 ^ 64)) with
  | .error .unsupportedPreparedCall => true | _ => false
-- The stricter gate does not change the old stock sequence path for bool.
#guard match readSequenceIndex .empty (.tuple [.int 4, .int 9]) (.bool true) with
  | .ok (.int 9) => true | _ => false
#guard match readTupleIndex .empty (.tuple [.int 4, .int 9]) (.bool true) with
  | .error .unsupportedPreparedCall => true | _ => false
#guard match readTupleIndex .empty (.tupleObject ⟨none, []⟩) (.int 0) with
  | .error failure => failure == Core.Closure.Executor.sequenceIndexError "tuple index out of range"
  | .ok _ => false
'''


def fixture(setup, expr):
    return (setup + 'def exercise():\n    global picked\n    picked = ' + expr
            + '\nexercise()\ntail = 8\n')


def collector(key, actuals='4, 9', assertion=None):
    body = f'global picked\npicked = items[{key}]\n'
    if assertion:
        body = assertion + '\n' + body
    return ('def collect(*items):\n' + indent(body, '    ') + 'def exercise():\n    collect(' + actuals
            + ')\nexercise()\ntail = 8\n')


def reference(label, source):
    space = {'__builtins__': {}}
    entered = []

    def trace(frame, event, value):
        if frame.f_code.co_filename == label and event == 'call' and frame.f_code.co_name in ('exercise', 'collect'):
            entered.append((frame.f_code.co_name, dict(frame.f_locals)))
        return trace

    previous = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, label, 'exec', dont_inherit=True, optimize=0), space)
    except NameError as exc:
        result = ('name', exc.name)
    except IndexError as exc:
        result = ('index', exc.args[0])
    except AssertionError as exc:
        result = ('assert', exc.args)
    except TypeError as exc:
        result = ('type', exc.args[0])
    else:
        result = ('normal', space['picked'])
    finally:
        sys.settrace(previous)
    assert ('tail' in space) == (result[0] == 'normal')
    if 'collect' in space:
        if 'exercise' in space:
            assert entered[0] == ('exercise', {}) and len(entered) == 2, entered
        else:
            assert len(entered) == 1, entered
        assert entered[-1][0] == 'collect' and type(entered[-1][1]['items']) is tuple, entered
    return result, entered


def lean_case(expected, mode, cells, invocations):
    if mode == 'compile':
        return '#guard linkedIndexRefused pythonSource'
    if mode == 'direct':
        return '#guard directCollectorBoundary pythonSource'
    if mode == 'fault':
        ordinary = '(.executorFault .unsupportedPreparedCall)'
        seeded = '(.error (.directCallFault .unsupportedPreparedCall))'
        bindings, calls = '[]', '[]'
    elif expected[0] == 'normal':
        value = expected[1]
        repr_value = (f'.text (Core.Text.ofString {json.dumps(value)})' if type(value) is str else f'.int ({value})')
        ordinary, seeded = '.normal', '(.ok ())'
        bindings, calls = f'[("picked", {repr_value}), ("tail", .int 8)]', '[("exercise", .ok .none)]'
    else:
        kind, argument = expected
        if kind == 'name':
            error = f'(.nameError {json.dumps(argument)})'
        elif kind == 'assert':
            assert len(argument) == 1 and type(argument[0]) is int
            error = f'(.raisedInstance (.assertionScalar (.int ({argument[0]}))))'
        else:
            assert kind == 'index'
            error = f'(indexError {json.dumps(argument)})'
        ordinary, seeded = f'(.raised {error})', f'(.error (.raised (.runtime {error})))'
        bindings, calls = '[]', f'[("exercise", .error (.raised (.runtime {error})))]'
    return f'#guard verifyLinkedIndex pythonSource {ordinary} {seeded} {cells} {bindings} {calls} {invocations}'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    assert sys.maxsize == (1 << 63) - 1
    target = 'target = (4, 9)\n'
    packed = '[some (.returnedTuple [.int 4, .int 9])]'
    bounds = ('index', 'tuple index out of range')
    overflow = ('index', "cannot fit 'int' into an index-sized integer")
    cases = []

    def add(label, source, expected, cells='[]', mode=None, invocations=1):
        cases.append((label, source, expected, cells, mode, invocations))

    for index, expected in [(0, ('normal', 4)), (1, ('normal', 9)), (-1, ('normal', 9)),
                            (-2, ('normal', 4)), (-3, bounds), (2, bounds), (2**63-1, bounds),
                            (-2**63, bounds), (2**63, overflow), (-2**63-1, overflow), (2**140, overflow)]:
        add(f'literal_{index}', fixture(target, f'target[{index}]'), expected)
    add('actual_empty_tuple', fixture('target = ()\n', 'target[-1]'), bounds)
    add('live_index', fixture(target + 'key = 1\nkey = 0\n', 'target[key]'), ('normal', 4))
    add('witnessed_tuple_and_alias', fixture('item = 4\ntarget = (item, 9)\nalias = target\ntarget = 7\n',
                                          'alias[1]'), ('normal', 9), packed)
    add('text_member', fixture('target = (4, "word")\n', 'target[1]'), ('normal', 'word'))
    add('receiver_before_index', fixture('', 'absent[missing]'), ('name', 'absent'))
    add('index_before_receiver_profile', fixture('target = 7\n', 'target[missing]'), ('name', 'missing'))
    add('index_error_before_rhs', fixture(target, 'target[3] + later'), bounds)
    add('non_tuple', fixture('target = 7\n', 'target[0]'), ('type', "'int' object is not subscriptable"), mode='fault')
    add('list_not_tuple', fixture('target = [4, 9]\n', 'target[0]'), ('normal', 4), '[some (flatListCell 0 [4, 9])]', 'fault', 2)
    add('noninteger_none', fixture(target + 'key = None\n', 'target[key]'),
        ('type', 'tuple indices must be integers or slices, not NoneType'), mode='fault')
    add('noninteger_bool', fixture(target + 'key = True\n', 'target[key]'), ('normal', 9), mode='fault')
    add('noninteger_bool_literal', fixture(target, 'target[True]'), ('normal', 9), mode='compile')
    add('computed_key_outside', fixture(target, 'target[0 + 1]'), ('normal', 9), mode='compile')
    add('display_receiver_outside', fixture('', '(4, 9)[0]'), ('normal', 4), mode='compile')
    add('collector_success', collector('-1'), ('normal', 9), packed)
    add('direct_collector_boundary',
        'def collect(*items):\n    return items[-1]\npicked = collect(4, 9)\ntail = 8\n',
        ('normal', 9), mode='direct')
    add('collector_empty', collector('0', actuals=''), bounds)
    add('collector_bounded_error', collector('2'), bounds, packed)
    add('collector_payload_pass', collector('1', assertion='assert items[0] == 4 and items[-1] == 9, items[8] + later'),
        ('normal', 9), packed)
    add('collector_payload_false', collector('1', assertion='assert items[0] == 0 and items[8] == 9, items[0] + items[1]'),
        ('assert', (13,)), packed)
    add('collector_message_index_error',
        collector('1', assertion='assert items[0] == 0 and items[8] == 9, items[9] + later'), bounds, packed)

    fixtures, rows = [], {}
    for label, source, expected, cells, mode, invocations in cases:
        reached, entered = reference(label, source)
        assert (reached == expected and type(reached[1]) is type(expected[1])), (label, reached, expected)
        fixtures.append((source, lean_case(expected, mode, cells, invocations)))
        rows[label] = {'cpython': reached, 'entry': entered, 'model_guard': fixtures[-1][1]}
    finite = 'Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs'
    imports = (*STOCK['IMPORTS'], f'import {finite}', f'meta import {finite}')
    with tempfile.TemporaryDirectory() as directory:
        fixture_path = Path(directory) / 'Fixture.py'
        STOCK['INTAKE']['check_lean_batch'](fixture_path, fixture_path.with_suffix('.lean'), fixtures,
                                            LEAN, extra_imports=imports)
    args.output.write_text(json.dumps(rows, indent=2) + '\n')
    print(f'{len(rows)} linked tuple index CPython, reached-state, projection, and refusal controls passed')


if __name__ == '__main__':
    main()
