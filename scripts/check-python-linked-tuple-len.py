#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare the linked, identity-checked tuple length comparison with CPython 3.13.5."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys
import tempfile
from textwrap import indent

SUPPORT = runpy.run_path(str(Path(__file__).with_name('check-python-sequence-index.py')))
STOCK = SUPPORT['STOCK']
PIN = 'tests/python/programs/original/k-python/programs/testfunctions2.py'
HASHES = {2: '6f2e610811d63c142de8f37da7fc0438eceb151beca8a3512ad40e6015b4eb33',
          3: '7c3667fea4e7d4acd8ef3f23c6df8082167e2205c903002489cb9f16f5323251',
          4: '14470a86030c3cf13b6af087e117625c42ffafab9b99b9812fe6c7c694c37781'}
LEAN = SUPPORT['LEAN'] + r'''
private def onlyLen (name : Option String) (placement : Seeded.SeedPlacement) : Namespace :=
  let bindings := name.toList.map fun key => (key, Value.builtin .len)
  match placement with
  | .builtin => ⟨[], bindings⟩
  | .preamble => ⟨bindings, []⟩

private def verifyLen (source : Source.Module) (name : Option String) (completion : Completion)
    (seededCompletion : Except Seeded.ModuleFailure Unit) (cells : List (Option Value))
    (calls : List (String × Result)) (bindings : Bindings) (entries invocations : Nat) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  return [Seeded.SeedPlacement.builtin, .preamble].all fun placement => Id.run do
    let space := onlyLen name placement
    let initial := State.ready (Seeded.callbackSession space .empty) compiled.instructions
    let (events, .finished reached actual) := runPrefix compiled.table 512 initial | return false
    let seeded := Seeded.run space compiled
    let entered := events.filter fun | .enter (.function _) => true | _ => false
    return actual == completion && entered.length == entries &&
      countProjected compiled.table rows 512 initial == some invocations && seeded.completion == seededCompletion &&
      heapView reached.heap == cells && heapView seeded.heap == cells && seeded.residual.builtins == space.builtins &&
      seeded.calls.all (·.observation.caught.isNone) &&
      seeded.calls.map (fun call => (call.callee, call.observation.result)) == calls &&
      bindings.all (fun (key, value) => (reached.globals key).map Seeded.seededValue == some value &&
        seeded.residual.lookupGlobal key == some value) &&
      ((reached.globals "tail").isSome == (completion == .normal)) &&
      ((seeded.residual.lookupGlobal "tail").isSome == seededCompletion.isOk)

private def directLenCollectorBoundary (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let space := onlyLen (some "len") .builtin
  let (events, .finished reached .normal) := runPrefix compiled.table 512
    (.ready (Seeded.callbackSession space .empty) compiled.instructions) | return false
  let seeded := Seeded.run space compiled
  let entered := events.filter fun | .enter (.function _) => true | _ => false
  return entered.length == 1 && heapView reached.heap == [some (.returnedTuple [.int 5, .int 6])] &&
    seeded.completion == .error .unsupported && heapView seeded.heap == [] &&
    seeded.calls.map (fun call => (call.callee, call.observation.result)) == [("b", .error .unsupported)] &&
    seeded.residual.lookupGlobal "tail" == none

-- A present Seed-only shadow cannot be represented in Ordinary's global
-- lookup. The existing callback classifies that projection gap as refusal.
private def seedOnlyCalleeBoundary (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let space : Namespace := ⟨[("len", .builtin .callable)], [("len", .builtin .len)]⟩
  let (_, .finished reached (.raised (.nameError "len"))) := runPrefix compiled.table 512
    (.ready (Seeded.callbackSession space .empty) compiled.instructions) | return false
  let seeded := Seeded.run space compiled
  return heapView reached.heap == [] && heapView seeded.heap == [] &&
    seeded.completion == .error .unsupported && seeded.residual.lookupGlobal "tail" == none &&
    seeded.residual.lookupGlobal "marker" == some (.int 8) &&
    seeded.calls.map (fun call => (call.callee, call.observation.result)) == [("exercise", .error .unsupported)]

private def linkedLenRefused (source : Source.Module) : Bool :=
  match compile source with
  | .error (.source (.functionBody .expressionShape)) => true
  | _ => false

open Core.Closure.Executor (invokeTupleLen invokeStockLen)
#guard match invokeTupleLen .empty (.stockBuiltin .len) [.tupleObject ⟨some 0, [.int 5]⟩] with
  | .error .unsupportedPreparedCall => true | _ => false
#guard match invokeTupleLen .empty (.stockBuiltin .len) [.tupleObject ⟨none, []⟩] with
  | .ok (.int 0) => true | _ => false
#guard match invokeStockLen .empty some [.int 5] with
  | .error (.defined (.raisedInstance (.message .typeError _))) => true | _ => false
#guard match invokeTupleLen .empty (.stockBuiltin .len) [.int 5] with
  | .error .unsupportedPreparedCall => true | _ => false
'''


def fixture(setup='', test='assert len(items) == 2', before=''):
    body = 'global marker\nmarker = 8\n' + before + test + '\n'
    return setup + 'marker = 7\ndef exercise():\n' + indent(body, '    ') + 'exercise()\ntail = 17\n'


def observe(label, source, seed_name, placement, seed_only=False):
    space = {'__builtins__': {}}
    if seed_name is not None:
        (space['__builtins__'] if placement == 'builtin' else space)[seed_name] = len
    if seed_only:
        space['len'] = callable
    entered = []

    def trace(frame, event, value):
        if frame.f_code.co_filename == label and event == 'call' and frame.f_code.co_name != '<module>':
            entered.append((frame.f_code.co_name, {k: v for k, v in frame.f_locals.items() if type(v) in (int, tuple)}))
        return trace

    previous = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, label, 'exec', dont_inherit=True, optimize=0), space)
    except UnboundLocalError as exc:
        outcome = ('unbound', exc.args[0])
    except NameError as exc:
        outcome = ('name', exc.name)
    except AssertionError as exc:
        outcome = ('assert', exc.args)
    except IndexError as exc:
        outcome = ('index', exc.args[0])
    except TypeError as exc:
        outcome = ('type', exc.args[0])
    else:
        outcome = ('normal', None)
    finally:
        sys.settrace(previous)
    assert ('tail' in space) == (outcome[0] == 'normal'), (label, space)
    assert 'marker' not in space or space['marker'] == 8, label
    return outcome, entered


def guard(case):
    mode = case['mode']
    if mode == 'compile':
        return '#guard linkedLenRefused pythonSource'
    if mode == 'direct':
        return '#guard directLenCollectorBoundary pythonSource'
    if mode == 'seed_only':
        return '#guard seedOnlyCalleeBoundary pythonSource'
    seed = case['seed']
    name = 'none' if seed is None else f'(some {json.dumps(seed)})'
    kind, payload = case['expected']
    if mode == 'fault':
        ordinary, seeded = '(.executorFault .unsupportedPreparedCall)', '(.error (.directCallFault .unsupportedPreparedCall))'
        calls = '[]'
    elif kind == 'normal':
        ordinary, seeded, calls = '.normal', '(.ok ())', '[("exercise", .ok .none)]'
    else:
        if kind == 'name':
            error = f'(.nameError {json.dumps(payload)})'
        elif kind == 'unbound':
            error = '(.unboundLocal 0)'
        elif kind == 'assert':
            error = f'(.raisedInstance (.assertionScalar (.int ({payload[0]}))))'
        else:
            assert kind == 'index'
            error = f'(indexError {json.dumps(payload)})'
        ordinary, seeded = f'(.raised {error})', f'(.error (.raised (.runtime {error})))'
        calls = f'[("exercise", .error (.raised (.runtime {error})))]'
    return (f'#guard verifyLen pythonSource {name} {ordinary} {seeded} {case["cells"]} '
            f'{calls} {case["bindings"]} {case["entries"]} {case["invocations"]}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    raw = (args.upstream / PIN).read_bytes()
    for n, digest in HASHES.items():
        assert hashlib.sha256(b''.join(raw.splitlines(keepends=True)[:n])).hexdigest() == digest
    assert hashlib.sha256(raw).hexdigest() == HASHES[4]
    prefix = b''.join(raw.splitlines(keepends=True)[:2]).decode()
    items = 'items = (5, 6)\n'
    normal = ('normal', None)
    packed = '[some (.returnedTuple [.int 5, .int 6])]'
    cases = {}

    def add(label, src, expected, seed='len', mode=None, cells='[]', entries=1,
            bindings='[("marker", .int 8)]', invocations=1):
        cases[label] = dict(source=src, expected=expected, seed=seed, mode=mode, cells=cells,
                            entries=entries, bindings=bindings, invocations=invocations)

    add('stock_only', fixture(items), normal)
    add('canonical_empty', fixture('items = ()\n', 'assert len(items) == 0'), normal)
    add('witnessed_tuple', fixture('a = 5\nitems = (a, 6)\n'), normal, cells=packed)
    add('builtins_alias', fixture(items, 'assert measure(items) == 2'), normal, seed='measure')
    add('frame_aliases', fixture(items, 'assert measure(actual) == 2', 'measure = len\nactual = items\n'), normal)
    add('missing_callee', fixture(items), ('name', 'len'), seed=None)
    add('callee_before_actual', fixture(), ('name', 'len'), seed=None)
    add('missing_actual', fixture(), ('name', 'items'))
    add('global_shadow_before_actual', fixture('len = 0\n'), ('name', 'items'))
    add('local_shadow_before_actual', fixture(before='len = 0\n'), ('name', 'items'))
    add('seed_only_shadow_transfer_boundary', fixture(), ('name', 'items'), mode='seed_only')
    add('local_unbound_callee', fixture(test='assert len(items) == 2\nlen = 0'),
        ('unbound', "cannot access local variable 'len' where it is not associated with a value"))
    add('global_shadow', fixture(items + 'len = 0\n'), ('type', "'int' object is not callable"), mode='fault')
    add('local_shadow', fixture(items, before='len = 0\n'), ('type', "'int' object is not callable"), mode='fault')
    add('live_global_write_shadow', fixture(items, before='global len\nlen = 0\n'),
        ('type', "'int' object is not callable"), mode='fault', bindings='[("marker", .int 8), ("len", .int 0)]')
    add('function_shadow', fixture('def len(arg):\n    return 2\n' + items), normal, mode='fault')
    add('nontuple_actual', fixture('items = 5\n'), ('type', "object of type 'int' has no len()"), mode='fault')
    add('list_outside', fixture('items = [5, 6]\n'), normal, mode='fault', cells='[some (flatListCell 0 [5, 6])]', invocations=2)
    add('false_compares_before_message', fixture(items, 'assert len(items) == 3, 19'), ('assert', (19,)))
    add('true_skips_message', fixture(items, 'assert len(items) == 2, missing'), normal)
    add('false_skips_len', fixture(test='assert False and len(items) == 2, 19'), ('assert', (19,)), seed=None)
    add('error_skips_len', fixture(test='assert first and len(items) == 2, 19'), ('name', 'first'), seed=None)
    add('missing_len_skips_message', fixture(items, 'assert len(items) == 2, missing'), ('name', 'len'), seed=None)
    add('literal_actual_outside', fixture(test='assert len((5, 6)) == 2'), normal, mode='compile')
    add('keyword_outside', fixture(items, 'assert len(obj=items) == 2'),
        ('type', 'len() takes no keyword arguments'), mode='compile')
    add('two_actuals_outside', fixture(items, 'assert len(items, items) == 2'),
        ('type', 'len() takes exactly one argument (2 given)'), mode='compile')

    def peer(actuals):
        return prefix + f'\ndef exercise():\n    b({actuals})\nexercise()\ntail = 17\n'

    add('actual_collector_stock_only', peer('5, 6'), normal, cells=packed, entries=2, bindings='[]')
    add('actual_collector_empty_seed', peer('5, 6'), ('name', 'len'), seed=None, cells=packed, entries=2, bindings='[]')
    add('actual_collector_skips_len', peer('4, 6'), ('assert', (10,)), seed=None,
        cells='[some (.returnedTuple [.int 4, .int 6])]', entries=2, bindings='[]')
    add('actual_collector_error_before_len', peer('5'), ('index', 'tuple index out of range'), seed=None,
        cells='[some (.returnedTuple [.int 5])]', entries=2, bindings='[]')
    add('direct_seeded_collector_unchanged', prefix + '\nb(5, 6)\ntail = 17\n', normal, mode='direct')

    fixtures, rows = [], {}
    for label, case in cases.items():
        observations = {placement: observe(label, case['source'], case['seed'], placement,
                                           case['mode'] == 'seed_only')
                        for placement in ('builtin', 'preamble')}
        assert all(result == case['expected'] for result, _ in observations.values()), (label, observations)
        snippet = guard(case)
        fixtures.append((case['source'], snippet))
        rows[label] = dict(cpython=observations, model_guard=snippet)
    finite = 'Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs'
    imports = (*STOCK['IMPORTS'], f'import {finite}', f'meta import {finite}')
    with tempfile.TemporaryDirectory() as directory:
        fixture_path = Path(directory) / 'Fixture.py'
        STOCK['INTAKE']['check_lean_batch'](fixture_path, fixture_path.with_suffix('.lean'), fixtures,
                                            LEAN, extra_imports=imports)
    args.output.write_text(json.dumps(dict(hashes=HASHES, controls=rows), indent=2) + '\n')
    print(f'{len(rows)} linked tuple length differential, priority, reached-state and refusal controls passed')


if __name__ == '__main__':
    main()
