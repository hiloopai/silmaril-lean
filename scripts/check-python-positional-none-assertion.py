#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check linked module call-result `is None` against CPython 3.13.5."""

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
HASH = '14470a86030c3cf13b6af087e117625c42ffafab9b99b9812fe6c7c694c37781'
LEAN = SUPPORT['LEAN'] + r'''
private def countAssertions {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable) (rows : CodeRows) :
    Nat → State scope → Option Nat
  | 0, _ => none
  | _ + 1, .finished _ _ => some 0
  | fuel + 1, .callingAssertion invocation .returnedNone rest => do
    let reached ← projectInvocation table rows invocation
    (countAssertions table rows fuel (advance table (.callingAssertion reached .returnedNone rest)).2).map (· + 1)
  | fuel + 1, state => countAssertions table rows fuel (advance table state).2

private def verifyNoneCall (source : Source.Module) (stock : Bool) (status : Completion)
    (seededStatus : Except Seeded.ModuleFailure Unit) (ordinaryCells seededCells : List (Option Value))
    (entries : Nat) (hasTail : Bool) (ordinaryBindings seededBindings : Bindings) (calls : List (String × Result)) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
  let len := if stock then [("len", Value.builtin .len)] else []
  return [Namespace.mk [] len, Namespace.mk len []].all fun space => Id.run do
    let initial := State.ready (Seeded.callbackSession space .empty) compiled.instructions
    let (events, .finished reached actual) := runPrefix compiled.table 512 initial | return false
    let seeded := Seeded.run space compiled
    let entered := events.filter fun | .enter (.function _) => true | _ => false
    return actual == status && entered.length == entries &&
      countAssertions compiled.table rows 512 initial == some 1 &&
      heapView reached.heap == ordinaryCells && heapView seeded.heap == seededCells && seeded.completion == seededStatus &&
      seeded.residual.builtins == space.builtins && seeded.calls.all (·.observation.caught.isNone) &&
      seeded.calls.map (fun call => (call.callee, call.observation.result)) == calls &&
      ordinaryBindings.all (fun (key, value) => (reached.globals key).map Seeded.seededValue == some value) &&
      seededBindings.all (fun (key, value) => seeded.residual.lookupGlobal key == some value) &&
      (reached.globals "tail").isSome == (hasTail && status == .normal) &&
      (seeded.residual.lookupGlobal "tail").isSome == (hasTail && seededStatus.isOk)

private def collectorPreflight (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let [.publish name top, .assertPositionalNone _ actuals] := compiled.instructions | return false
  let context : Seeded.CallContext := { table := compiled.table, heap := .empty, fuel := 128 }
  let stock : Namespace := ⟨[], [("len", .builtin .len)]⟩
  let published := Seeded.runInstructionsIn stock context [Instruction.publish (scope := compiled.checked.tree.scope) name top]
  let context := context.recordPublication top
  let fn := top.closure
  let values := actuals.map Value.int
  let prepare := Seeded.prepareDirectCollector? published.residual
  let accepted := (prepare context fn values).isSome
  let escaped := prepare { context with published := [], escaped := [fn] } fn values
  let saved := prepare { context with savedPublished := [fn] } fn values
  let tuple := { fn with closureTuple := some ⟨0⟩ }
  let missing := { fn with code := { fn.code with key := fn.code.key + 4 } }
  let wrongLayout : Core.Closure.Function := { code := ⟨fn.code.key, ⟨0, 0, 0⟩⟩, captures := #v[] }
  let captured : Core.Closure.Function := { code := ⟨fn.code.key, ⟨1, 0, 1⟩⟩, captures := #v[⟨0⟩] }
  let captureTable : Core.Closure.Executor.CodeTable := fun _ =>
    some ⟨⟨1, 0, 1⟩, { parameters := ⟨[.local 0], by decide⟩, body := .ret (.literal .none), collectPositionals := true }⟩
  let fixedTable : Core.Closure.Executor.CodeTable := fun _ =>
    some ⟨⟨1, 0, 0⟩, { parameters := ⟨[.local 0], by decide⟩, body := .ret (.literal .none) }⟩
  let noSlotTable : Core.Closure.Executor.CodeTable := fun _ =>
    some ⟨⟨1, 0, 0⟩, { parameters := ⟨[], by decide⟩, body := .ret (.literal .none), collectPositionals := true }⟩
  let overlay := (context.heap.writeGlobal "alias" (.function fn)).writeGlobal "marker" (.int 8)
  let test : Instruction compiled.checked.tree.scope := .assertPositionalNone "alias" actuals
  let cutoff := Seeded.runInstructionsIn published.residual { context with heap := overlay, fuel := 1 } [test]
  let entered := Seeded.runInstructionsIn published.residual { context with heap := overlay } [test]
  let masked := Seeded.runInstructionsIn (published.residual.bindGlobal "len" (.builtin .callable)) context
    [Instruction.assertPositionalNone (scope := compiled.checked.tree.scope) name actuals]
  return accepted && escaped.isNone && saved.isNone &&
    (prepare { context with published := [tuple] } tuple values).isNone &&
    (prepare { context with published := [missing] } missing values).isNone &&
    (prepare { context with published := [wrongLayout] } wrongLayout values).isNone &&
    (prepare { context with published := [captured], table := captureTable } captured values).isNone &&
    (prepare { context with frameBuiltins := some ⟨0⟩ } fn values).isNone &&
    (prepare { context with table := fixedTable } fn values).isNone &&
    (prepare { context with table := noSlotTable } fn values).isNone &&
    (prepare context fn [.int 1, .int 2, .int 3, .int 4]).isNone &&
    (prepare context fn [.int 5, .bool false]).isNone &&
    cutoff.completion == .error .directCallFuelExhausted && cutoff.calls.isEmpty &&
    cutoff.residual.lookupGlobal "alias" == some (.function fn) &&
    cutoff.residual.lookupGlobal "marker" == some (.int 8) &&
    heapView cutoff.heap == [some (.returnedTuple [.int 5, .int 6])] && cutoff.heap.globalWrites.isEmpty &&
    entered.completion == .ok () && entered.calls.map (fun call => (call.callee, call.observation.result)) ==
      [("alias", .ok .none)] && heapView entered.heap == heapView cutoff.heap &&
    masked.completion == .error .unsupported && heapView masked.heap == heapView entered.heap &&
    masked.calls.map (fun call => (call.callee, call.observation.result)) == [(name, .error .unsupported)]

private def collectorFrameGuard (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let key := Core.Closure.Class.attributeKey
  let ambient : Namespace := ⟨[], [("len", .builtin .len)]⟩
  let run (mapping : Core.Closure.Value) (overlay : Bool := false) : Seeded.Observation × Bool :=
    let (cell, heap) := Core.Closure.Heap.empty.allocate mapping
    let heap := if overlay then heap.writeGlobal "len" (.stockBuiltin .len) else heap
    let reached := Seeded.runWithFrameBuiltins ambient compiled heap ⟨cell.address⟩
    (reached, reprStr (reached.heap.lookup cell) == reprStr (some (some mapping)))
  let (empty, emptyIntact) := run (.dictionaryData [])
  let (custom, customIntact) := run (.namespaceDictionaryData [(key "kept", .atom (.int 8))])
  let (shadow, shadowIntact) := run (.dictionaryData [(key "len", .none)])
  let (selected, selectedIntact) := run (.namespaceDictionaryData [(key "len", .buildClass)])
  let (live, liveIntact) := run (.dictionaryData [(key "len", .none)]) true
  let (bad, badIntact) := run (.int 7)
  let calls (observed : Seeded.Observation) : List (String × Result) :=
    observed.calls.map fun item => (item.callee, item.observation.result)
  let reached (obs : Seeded.Observation) := obs.heap.next == 2 && obs.heap.globalWrites.isEmpty &&
    (heapView obs.heap).drop 1 == [some (.returnedTuple [.int 5, .int 6])] &&
    obs.residual.lookupGlobal "marker" == some (.int 5) && obs.residual.builtins == ambient.builtins
  let absent : Seeded.ModuleFailure := .raised (.runtime (.nameError "len"))
  return emptyIntact && customIntact && shadowIntact && selectedIntact && liveIntact && badIntact &&
    [empty, custom].all (fun obs => obs.completion == .error absent && reached obs &&
      calls obs == [("b", .error (.raised (.runtime (.nameError "len"))))]) &&
    shadow.completion == .error (.directCallFault .unsupportedPreparedCall) && reached shadow && shadow.calls.isEmpty &&
    selected.completion == .error .unsupported && reached selected && calls selected == [("b", .error .unsupported)] &&
    live.completion == .ok () && reached live && calls live == [("b", .ok .none)] &&
    bad.completion == .error .unsupported && bad.heap.next == 1 && bad.residual.lookupGlobal "marker" == some (.int 7) &&
    calls bad == [("b", .error .unsupported)]

private def collectorFrameCustom (source : Source.Module) : Bool := Id.run do
  let .ok compiled := compile source | return false
  let key := Core.Closure.Class.attributeKey
  let ambient : Namespace := ⟨[], [("flag", .int 99)]⟩
  let mapping : Core.Closure.Value := .dictionaryData [(key "flag", .int 8)]
  let (cell, heap) := Core.Closure.Heap.empty.allocate mapping
  let reached := Seeded.runWithFrameBuiltins ambient compiled heap ⟨cell.address⟩
  return reached.completion == .ok () && reached.heap.next == 2 &&
    reprStr (reached.heap.lookup cell) == reprStr (some (some mapping)) &&
    reached.residual.lookupGlobal "marker" == some (.int 8) && reached.residual.builtins == ambient.builtins &&
    reached.calls.map (fun call => (call.callee, call.observation.result)) == [("b", .ok .none)]

private def positionalNoneOutside (source : Source.Module) (message : Bool) : Bool :=
  match compile source with
  | .error (.source (.scalar .expressionProfile)) => !message
  | .error (.source (.scalar .assertionMessage)) => message
  | _ => false
'''


def fixture(body, assertion='assert b(5, 6) is None', signature='*x', middle=''):
    return ('marker = 7\ndef b(' + signature + '):\n' + indent(body + '\n', '    ')
            + middle + assertion + '\ntail = 17\n')


def observe(label, source, stock, placement):
    space = {'__builtins__': {}}
    if stock:
        (space['__builtins__'] if placement == 'builtin' else space)['len'] = len
    calls = []

    def trace(frame, event, arg):
        if frame.f_code.co_filename == label and frame.f_code.co_name == 'b' and event in ('call', 'return'):
            calls.append((event, frame.f_locals.copy(), arg))
        return trace

    previous = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, label, 'exec', dont_inherit=True, optimize=0), space)
    except (NameError, AssertionError, TypeError, IndexError) as exc:
        result = (type(exc).__name__, exc.args)
    else:
        result = ('normal', ())
    finally:
        sys.settrace(previous)
    marker = space.get('marker')
    assert ('tail' in space) == (result[0] == 'normal' and 'tail = 17' in source), label
    return result, calls, marker


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    raw = (args.upstream / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == HASH
    normal = ('normal', ())
    assertion = ('AssertionError', ())
    type_error = ('TypeError', ("'int' object is not callable",))
    name_len = ('NameError', ("name 'len' is not defined",))
    no_seeded = '(.error .unsupported)'
    calls_refuse = '[("b", .error .unsupported)]'
    assertion_status = '(.error (.raised (.assertionError .empty)))'
    cases = {}

    def add(label, src, cpython, status='.normal', seeded=no_seeded, calls=calls_refuse, stock=False,
            cells='[]', seedcells='[]', entries=1, marker=None, actuals=None, model_marker=None,
            seeded_marker=None):
        cases[label] = dict(source=src, expected=cpython, status=status, seeded=seeded, calls=calls, stock=stock,
                            cells=cells, seedcells=seedcells, entries=entries, marker=marker, actuals=actuals,
                            model_marker=model_marker, seeded_marker=seeded_marker)

    packed = '[some (.returnedTuple [.int 5, .int 6])]'
    def collect(label, src, cpython, status='.normal', *, returned=None, error=None, fault=None,
                cells=packed, marker=5, actuals=(5, 6), stock=False, callee='b'):
        if error:
            seeded, calls = f'(.error (.raised {error}))', f'[("{callee}", .error (.raised {error}))]'
        elif fault:
            seeded, calls = f'(.error (.directCallFault {fault}))', '[]'
        elif returned:
            seeded, calls = assertion_status, f'[("{callee}", .ok {returned})]'
        else:
            seeded, calls = '(.ok ())', f'[("{callee}", .ok .none)]'
        add(label, src, cpython, status, seeded, calls, stock, cells, cells, marker=marker,
            actuals={'x': actuals}, model_marker=marker, seeded_marker=marker)

    collect('real_len_only', raw.decode(), normal, stock=True, marker=None)
    collect('real_empty', raw.decode(), name_len, '(.raised (.nameError "len"))',
            error='(.runtime (.nameError "len"))', marker=None)
    write = 'global marker\nmarker = x[0]\n'
    collect('collector_effect_and_implicit_none', fixture(write.rstrip()), normal)
    collect('collector_actual_false', fixture(write + 'return result', middle='result = False\n'),
            assertion, '.assertionError', returned='(.bool false)')
    collect('collector_actual_zero', fixture(write + 'return 0'), assertion, '.assertionError', returned='(.int 0)')
    collect('collector_returns_witnessed_tuple', fixture(write + 'return x'), assertion, '.assertionError',
            returned='(.tupleObject ⟨some 0, [.int 5, .int 6]⟩)')
    collect('collector_missing_name_before_identity', fixture(write + 'return missing'),
            ('NameError', ("name 'missing' is not defined",)), '(.raised (.nameError "missing"))',
            error='(.runtime (.nameError "missing"))')
    collect('collector_index_error_before_identity', fixture(write + 'return x[2]'),
            ('IndexError', ('tuple index out of range',)), '(.raised (indexError "tuple index out of range"))',
            error='(.runtime (indexError "tuple index out of range"))')
    collect('collector_operand_fault_before_identity', fixture(write + 'return x[key]', middle='key = False\n'),
            assertion, '(.executorFault .unsupportedPreparedCall)', fault='.unsupportedPreparedCall')
    collect('canonical_empty_collector', fixture('pass', 'assert b() is None'), normal,
            marker=7, actuals=(), cells='[]')
    collect('signed_single_actual', fixture('pass', 'assert b(-9) is None'), normal,
            marker=7, actuals=(-9,), cells='[some (.returnedTuple [.int (-9)])]')
    collect('three_in_order', fixture('pass', 'assert b(9, -8, 7) is None'), normal,
            marker=7, actuals=(9, -8, 7), cells='[some (.returnedTuple [.int 9, .int (-8), .int 7])]')
    add('already_authorized_nullary', fixture('global marker\nmarker = 8', 'assert b() is None', ''),
        normal, seeded='(.ok ())', calls='[("b", .ok .none)]', marker=8, actuals={}, model_marker=8, seeded_marker=8)
    add('nullary_receipt_is_actual_false',
        fixture('global marker\nmarker = 8\nreturn result', 'assert b() is None', '', middle='result = False\n'),
        assertion, '.assertionError', assertion_status, '[("b", .ok (.bool false))]',
        marker=8, actuals={}, model_marker=8, seeded_marker=8)
    add('nullary_body_failure_priority', fixture('global marker\nmarker = 8\nreturn missing', 'assert b() is None', ''),
        ('NameError', ("name 'missing' is not defined",)), '(.raised (.nameError "missing"))',
        '(.error (.raised (.runtime (.nameError "missing"))))', '[("b", .error (.raised (.runtime (.nameError "missing"))))]',
        marker=8, actuals={}, model_marker=8, seeded_marker=8)
    add('body_fault_before_identity',
        fixture('global marker\nmarker = 8\nreturn items[key]', 'assert b() is None', '',
                middle='items = (5, 6)\nkey = False\n'),
        assertion, '(.executorFault .unsupportedPreparedCall)', '(.error (.directCallFault .unsupportedPreparedCall))',
        '[]', marker=8, actuals={}, model_marker=8, seeded_marker=8)
    add('ordinary_fixed_int_arguments', fixture('pass', signature='a, c'), normal,
        marker=7, actuals={'a': 5, 'c': 6})
    add('arity_before_entry', fixture('pass', signature='a'),
        ('TypeError', ('b() takes 1 positional argument but 2 were given',)), '(.raised (.positionalArity 1 2))',
        entries=0, marker=7)
    add('missing_callee', 'assert b(5, 6) is None\ntail = 17\n', ('NameError', ("name 'b' is not defined",)),
        '(.raised (.nameError "b"))', '(.error (.raised (.runtime (.nameError "b"))))',
        '[("b", .error (.raised (.runtime (.nameError "b"))))]', entries=0)
    add('live_shadow', fixture('pass', middle='b = 0\n'), type_error, '(.raised .notCallable)',
        '(.error (.raised (.runtime .notCallable)))', '[("b", .error (.raised (.runtime .notCallable)))]', entries=0, marker=7)
    collect('live_alias', fixture('pass', 'assert alias(5, 6) is None', middle='alias = b\nb = 0\n'),
            normal, marker=7, callee='alias')
    add('nested_call_outside_seeded', fixture('peer()', middle='def peer():\n    pass\n'), normal,
        cells=packed, marker=7, actuals={'x': (5, 6)}, entries=2)
    prefix = b''.join(raw.splitlines(keepends=True)[:2]).decode()
    collect('collector_lazy_false_skips_missing_len', prefix + '\nassert b(4, 6) is None\n',
            ('AssertionError', (10,)), '(.raised (.raisedInstance (.assertionScalar (.int 10))))',
            error='(.runtime (.raisedInstance (.assertionScalar (.int 10))))',
            cells='[some (.returnedTuple [.int 4, .int 6])]', marker=None, actuals=(4, 6))
    for label, text in {
        'four_outside': 'assert b(1, 2, 3, 4) is None',
        'bool_outside': 'assert b(True) is None',
        'live_actual_outside': 'assert b(marker) is None',
        'keyword_outside': 'assert b(x=5) is None',
        'negated_outside': 'assert b(5, 6) is not None',
        'reversed_outside': 'assert None is b(5, 6)',
        'other_singleton_outside': 'assert b(5, 6) is False',
        'message_outside': 'assert b(5, 6) is None, missing',
        'chained_outside': 'assert b(5, 6) is None is None',
    }.items():
        add(label, fixture('pass', text, signature='x' if label == 'keyword_outside' else '*x'),
            assertion if label in ('negated_outside', 'other_singleton_outside') else normal, status=None, marker=7)

    fixtures, rows = [], {}
    for label, case in cases.items():
        observations = {where: observe(label, case['source'], case['stock'], where) for where in ('builtin', 'preamble')}
        for status, events, marker in observations.values():
            assert status == case['expected'] and marker == case['marker'], (label, observations)
            if case['status'] is not None:
                reached = [locals_ for event, locals_, _ in events if event == 'call']
                assert reached == ([] if case['actuals'] is None else [case['actuals']]), (label, observations)
        def binding(marker):
            return '[]' if marker is None else f'[("marker", .int {marker})]'

        has_tail = 'tail = 17' in case['source']
        check = ('positionalNoneOutside pythonSource ' + str(label == 'message_outside').lower()) if case['status'] is None else (
            f'verifyNoneCall pythonSource {str(case["stock"]).lower()} {case["status"]} {case["seeded"]} '
            f'{case["cells"]} {case["seedcells"]} {case["entries"]} {str(has_tail).lower()} {binding(case["model_marker"])} '
            f'{binding(case["seeded_marker"])} {case["calls"]}')
        guards = f'-- {label}\n#guard {check}'
        if label == 'real_len_only':
            guards += '\n#guard collectorPreflight pythonSource'
        fixtures.append((case['source'], guards))
        rows[label] = dict(cpython=observations, model_guard=check)
    frame_source = fixture('global marker\nmarker = x[0]\nassert len(x) == 2')
    fixtures.append((frame_source, '#guard collectorFrameGuard pythonSource'))
    custom_source = fixture('global marker\nmarker = flag')
    explicit = {'__builtins__': {'flag': 8}}
    exec(compile(custom_source, 'frame_custom', 'exec', dont_inherit=True), explicit)
    assert explicit['marker'] == 8 and explicit['b'].__builtins__ is explicit['__builtins__']
    fixtures.append((custom_source, '#guard collectorFrameCustom pythonSource'))
    finite = 'Silmaril.Languages.Python.Core.Closure.Finite.Executor.Defs'
    imports = (*STOCK['IMPORTS'], f'import {finite}', f'meta import {finite}')
    with tempfile.TemporaryDirectory() as directory:
        fixture_path = Path(directory) / 'Fixture.py'
        STOCK['INTAKE']['check_lean_batch'](fixture_path, fixture_path.with_suffix('.lean'), fixtures,
                                            LEAN, extra_imports=imports)
    args.output.write_text(json.dumps(dict(hash=HASH, controls=rows), indent=2) + '\n')
    print(f'{len(rows)} call-result identity, refusal, reached-state and projection controls passed')


if __name__ == '__main__':
    main()
