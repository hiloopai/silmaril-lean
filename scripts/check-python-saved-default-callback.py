#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential replay of saved-default lambda callbacks and collector returns."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-saved-default-helper-actual.py'))
REPLAY = PEER['REPLAY']
DIAGNOSTIC = 'did not raise exception'

LEAN = PEER['LEAN'].split('open Core.Module.SeededCall (Namespace)', 1)[0] + r'''
open Core.Closure (Heap)
open Core.Module.SeededCall (Namespace Bindings)

private def spaceFor (profile : String) : Namespace :=
  let classes : Bindings := [("TypeError", .exceptionClass .typeError), ("ValueError", .exceptionClass .valueError),
    ("Exception", .exceptionClass .exception)]
  let helpers : Bindings := [("___assertEqual", .helper .assertEqual),
    ("___assertRaises", .helper (.assertRaises (.text "did not raise exception")))]
  match profile with
  | "empty" => ⟨[], classes⟩
  | "helpers_only" => ⟨[], helpers⟩
  | "preamble" => ⟨helpers, classes⟩
  | _ => ⟨[], helpers ++ classes⟩

private def heapOf : Core.Closure.Executor.State → Heap
  | .running heap .. | .delivering heap .. | .receiving heap .. | .finished heap .. | .faulted heap .. => heap

private def outcome {scope : Source.Scope} (result : List Core.Closure.Executor.Event × State scope) : Json :=
  let (events, state) := result
  let detail := match state with
    | .finished reached completion =>
      let assertionText := match completion.handlerInstance? with
        | some (.message .assertionError text) => some (text.points.map UInt32.toNat)
        | _ => none
      Json.mkObj [("completion", toJson (reprStr completion)), ("heap", viewHeap reached.heap),
        ("tail", toJson (reached.globals "tail").isSome), ("assertion", toJson assertionText),
        ("marker", toJson ((reached.globals "marker").map viewValue))]
    | .selectedCallback _ _ active _ => Json.mkObj [("callback_live", toJson true), ("heap", viewHeap (heapOf active.project))]
    | .selectedTupleCall call .. => Json.mkObj [("tuple_live", toJson true), ("heap", viewHeap (heapOf call.active.project))]
    | _ => Json.null
  Json.mkObj [("detail", detail), ("events", toJson (events.map viewEvent))]

/-- Start from a real selected invocation and perturb only its reached write
log or the namespace handed off to the next step. -/
private def carryBoundary {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (space : Namespace) (initial : State scope) : Bool := Id.run do
  let .selectedCallback session selected active rest := (runPrefix table 2 initial).2 | return false
  let terminal := (Core.Closure.Executor.runPrefixWith table session.globals session.classBuilder 64 active.project).2
  let .finished heap result := terminal | return false
  let .afterCallbackPublication reached closure site tail := settleCallback session selected (.ordinary terminal) rest |
    return false
  let witness : Seeded.AdjacentPublication := ⟨selected.callback, selected.closure⟩
  let space := space.bindGlobal selected.callback (.function selected.closure)
  let kept := Seeded.settleAdjacentCallback space session.globals witness site.outer selected terminal
  let dropped := [heap.writeGlobal "marker" (.int 1), heap.writeGlobal selected.callback (.function selected.closure)]
  let noWrites := dropped.all fun changed => Id.run do
    let .ready ordinary _ := settleCallback session selected (.ordinary (.finished changed result)) rest | return false
    let seeded := Seeded.settleAdjacentCallback space session.globals witness site.outer selected (.finished changed result)
    return seeded.retained.isNone && seeded.outcome.1.binding.isOk && seeded.outcome.1.calls.length == 1 &&
      (ordinary.globals "marker").map viewValue == ((seeded.outcome.1.reachedNamespace space).lookupGlobal "marker").bind
        (fun value => (Seeded.ordinaryValue? value).map viewValue) &&
      viewHeap ordinary.heap == viewHeap seeded.outcome.2
  let changed := reached.bindGlobal selected.callback (.int 99)
  let .finished _ .scalarProfile := (advance table (.afterCallbackPublication changed closure site tail)).2 | return false
  let paused := Seeded.settleAdjacentCallback space session.globals witness site.outer selected active.project
  let faulted := Seeded.settleAdjacentCallback space session.globals witness site.outer selected
    (.faulted heap [] .unsupportedPreparedCall)
  return noWrites && kept.retained.isSome && paused.retained.isNone && paused.outcome.1.calls.isEmpty &&
    faulted.retained.isNone && faulted.outcome.1.calls.isEmpty

private def defaultsAt (table : Core.Closure.Executor.CodeTable) (value : Option Core.Closure.Value) : Json :=
  match value with
  | some (.function fn) =>
    match Core.Closure.Dispatch.resolve table fn.code with
    | .ok definition => Json.mkObj [("descriptor", toJson (reprStr fn)),
        ("arity", toJson definition.parameters.slots.length), ("collector", toJson definition.collectPositionals),
        ("values", toJson (definition.savedPositionals.map fun saved => saved.values.map viewValue))]
    | .error _ => Json.null
  | _ => Json.null

-- Reject a missing, origin-backed, or payload-mismatched child descriptor.
private def childGuards : Bool := Id.run do
  let atom := Core.Module.TupleDispatch.Element.int 3
  let (child, heap) := Heap.empty.materializeFreshTuple [atom]
  let (_, originHeap) := Heap.empty.saveTupleOrigin atom []
  let good := Core.Closure.TupleEquality.returnElement? heap child
  let .tupleObject object := child | return false
  let forged := Core.Closure.Value.tupleObject { object with contents := [.int 4] }
  return (good.bind fun item => (Core.Closure.Value.ofTupleElement item).tupleObject?) == some object &&
    (Core.Closure.TupleEquality.returnElement? Heap.empty child).isNone &&
    (Core.Closure.TupleEquality.returnElement? originHeap child).isNone &&
    (Core.Closure.TupleEquality.returnElement? heap forged).isNone

#guard childGuards

private def summarize (tag profile : String) (source : Source.Module) : IO Unit := do
  let data := match compile source with
    | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
    | .ok compiled =>
      let (_, heap) := Heap.empty.allocate (.int 37)
      let space := spaceFor profile
      let initial := State.ready (Seeded.callbackSession space heap) compiled.instructions
      let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
      let ordinary := runPrefix compiled.table 256 initial
      let finite := runPrefixFinite rows 256 initial
      let trace := (List.range 128).map fun fuel => outcome (runPrefix compiled.table fuel initial)
      let seeded := Seeded.run space compiled heap (if profile == "cutoff" then 2 else 256)
      let stale := match compiled.instructions with
        | [.publish first other, .publish name fn, instruction] => Id.run do
          let published := Seeded.runInstructions space [Instruction.publish (scope := compiled.checked.tree.scope) first other,
            .publish name fn] compiled.table heap
          let witness : Seeded.AdjacentPublication := ⟨name, fn.closure⟩
          let changed := heap.writeGlobal name other.value
          let context : Seeded.CallContext := {
            table := compiled.table
            heap := changed
            fuel := 256
            savedPublished := [fn.closure, other.closure] }
          let some site := SelectedCallback.Site.check? name instruction | return false
          let session := Seeded.callbackSession published.residual changed
          let ordinary := (advance compiled.table (.afterCallbackPublication session fn.closure site
            ([] : List (Instruction compiled.checked.tree.scope)))).2
          let .finished _ .scalarProfile := ordinary | return false
          let some (effect, reached) := Seeded.observeAdjacentCallback? published.residual context (some witness) instruction |
            return false
          let .error .unsupported := effect.binding | return false
          let .some (.function live) := (effect.reachedNamespace published.residual).lookupGlobal name | return false
          return live == other.closure && effect.calls.isEmpty && viewHeap reached == viewHeap heap
        | _ => false
      let publications := fun name =>
        let published := fun state : State compiled.checked.tree.scope => match state with
          | .finished reached _ => defaultsAt compiled.table (reached.globals name)
          | _ => Json.null
        let value := (seeded.residual.lookupGlobal name).bind Seeded.ordinaryValue?
        [published ordinary.2, published finite.2, defaultsAt compiled.table value]
      Json.mkObj [("ordinary", outcome ordinary), ("finite", outcome finite), ("stale_rejected", toJson stale),
        ("f3", toJson (publications "f3")), ("f4", toJson (publications "f4")),
        ("carry_boundary", toJson (tag == "repeat" && carryBoundary compiled.table space initial)),
        ("prefix_parity", toJson (trace == (List.range 128).map fun fuel => outcome (runPrefixFinite rows fuel initial))),
        ("live_prefixes", toJson ((List.range 128).filterMap fun fuel => match runPrefix compiled.table fuel initial with
          | (events, state@(.selectedCallback ..)) => some (outcome (events, state)) | _ => none)),
        ("nested_prefixes", toJson (if tag != "nested_cutoff" then [] else
          (List.range 16).filterMap fun fuel => match runPrefix compiled.table fuel initial with
          | (events, state@(.selectedTupleCall ..)) => some (outcome (events, state)) | _ => none)),
        ("seeded", toJson (reprStr seeded.completion)), ("seeded_heap", viewHeap seeded.heap),
        ("tail", toJson (seeded.residual.lookupGlobal "tail").isSome),
        ("marker", toJson ((seeded.residual.lookupGlobal "marker").bind Seeded.ordinaryValue? |>.map viewValue)),
        ("receipts", toJson (seeded.calls.map fun call => Json.arr #[toJson call.callee,
          toJson (reprStr call.observation.result), toJson (call.observation.caught.map reprStr)]))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''


def cpython(tag, profile, source, helpers):
    classes = {'TypeError': TypeError, 'ValueError': ValueError, 'Exception': Exception}
    env = {'__builtins__': {} if profile == 'helpers_only' else classes}
    if profile != 'empty':
        (env if profile == 'preamble' else env['__builtins__']).update(helpers)
    helper_code = helpers['___assertRaises'].__code__
    callbacks, f3_callbacks, raised, entered, collector_returns = [], [], [], [], []

    def trace(frame, event, arg):
        if frame.f_code is helper_code:
            if event == 'call':
                local = frame.f_locals
                callbacks.append([local['func'] is env.get('f2'), list(local['args'])])
                f3_callbacks.append(local['func'] is env.get('f3'))
            elif event == 'exception':
                raised.append(arg[1])
        elif frame.f_code.co_filename == tag and frame.f_code.co_name in ('<lambda>', 'f3'):
            if event == 'call':
                entered.append(list(frame.f_locals.values()))
            elif event == 'return' and 'c' in frame.f_locals and isinstance(frame.f_locals['c'], tuple):
                c = frame.f_locals['c']
                collector_returns.append([arg, arg is c or (isinstance(arg, tuple) and len(arg) == 3 and arg[2] is c)])
        return trace

    error = None
    old = sys.gettrace()
    try:
        sys.settrace(trace)
        exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), env)
    except Exception as exc:
        error = exc
    finally:
        sys.settrace(old)
    return dict(error=None if error is None else [type(error).__name__, *error.args],
                same_error=any(error is inner for inner in raised), tail='tail' in env, marker=env.get('marker'),
                callbacks=callbacks, f3_callbacks=f3_callbacks, f3=getattr(env.get('f3'), '__defaults__', None),
                entered=entered, collector_returns=collector_returns, f4=getattr(env.get('f4'), '__defaults__', None),
                raised=[[type(exc).__name__, *exc.args] for exc in raised])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    pin = args.upstream / 'tests/python/programs/original/lambda-py/python-reference/functions/lambda_defaults.py'
    raw = pin.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == 'c2aa209100a8ae099b184ec029e945af540ba89cd30def7acdae1502f2e40849'
    exact = b''.join(raw.splitlines(keepends=True)[:13])
    assert hashlib.sha256(exact).hexdigest() == 'f46b7c909018997bda082c6f2d41d8a758e71c5a3e7ea870bc895740c926d9be'
    audited = {
        14: '1bc6cbe158f215c9395cc5137b95e234b23d0943806d61e869565cfa5f1879c2',
        15: '0e8c94e72f95a76ba8a9e2ccfef6415c508770df935951e02dcdb365f7240f30',
        16: '2548e9a8737c28e58bf7a7890ac7b0aaf97fcd858ab444dc2a9a03a6e499af8b',
        17: '05742ea2047206b1877c473c846961298fdcabb9eb5ac9073fec453721641218',
        18: 'cf180f9a13f0be649e7b556028ac17584bb42db58f2500a2621ba40b431bf8fb',
        19: '9a77f00ba0489d4657419a64627464c66bd9ce9ee3b7b76ba77232ebfead86c3',
        20: 'b2b9b24736d1aa3dcf18adb37e592af7d7dfaf7ae4574ee7d2cf93364c52e381',
        21: '98753405153765949d6453c9ca38052384c2a1235d20a87875bd192d729645d7',
        22: 'ef0266d7e9d993f5b505d7d40a49afc95de5c7367e3e8c32f60ed45d89cbef67',
        23: 'f96cfbd8671eecaf8d07b225c92431c94bcc5578f8731caefa5f9dd5d2e39204',
        24: '394d5468599d618e1f82ec8e31fcb254f1445964028da190a1d53b195f016608',
        25: 'eecc457f2af63cd60fd21fb946efcc32618e11c7997776d6044bab32a1322fe7',
        26: '21183a1761ea31f248df8dd98f9d5ef160a3be55f5d4dad5b606bda0643dd38a',
        27: 'd508c80412e1fd1f34124faac27fc51b532ca9b42f1e7a741dffc2e116deb7a4',
        28: '4df7c45e7707953b0edcf74c8e8e4551d0ec9fc9c7bdcec07e775c3849d24a43',
        29: 'bdcbe058971a8e2506bea832e1d15571775b7174009ea6952a569b2723252d91',
        30: 'd78094f55913302a3aab9f7418804a1074fc6d98a141ca7faf0f4ea2b1207d74',
        31: '5a406eae7e1c8014006c15715716e48848e7bf5cd80bdc68a79f34c7c3fe76fd',
    }
    prefixes = {n: b''.join(raw.splitlines(keepends=True)[:n]) for n in audited}
    assert all(hashlib.sha256(source).hexdigest() == audited[n] for n, source in prefixes.items())
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](args.upstream)
    publish = 'f2 = lambda a,b=2,c=3: (a,b,c)\n'
    call = '___assertRaises(TypeError, f2)\n'
    cases = {p: (p, exact.decode()) for p in ('builtin', 'preamble', 'empty', 'helpers_only')}
    cases.update({f'{p}_{n}': (p, source.decode()) for n, source in prefixes.items() for p in ('builtin', 'preamble')})
    cases.update({f'{p}_whole': (p, raw.decode()) for p in ('builtin', 'preamble')})
    parameters = ','.join(f'{chr(97+i)}={i+1}' for i in range(8))
    all_saved = 'f3=lambda a=1,b=2,c=3:(a,b,c)\n'
    rest = 'f4=lambda a,b=2,*c:c\n'
    fixed = 'f4=lambda a,b=2,*c:(a,b)\n'
    nested = 'f4=lambda a,b=2,*c:(a,b,c)\n'
    ncall = '___assertEqual(f4(11,22,33,44),(11,22,(33,44)))\n'
    cases.update({
        'nested_default_environment': ('empty', raw.decode()),
        'nested_alias': ('preamble', 'check=___assertEqual\n' + nested + ncall.replace('___assertEqual', 'check')),
        'nested_unequal': ('builtin', nested + ncall.replace('(33,44)', '(44,33)') + 'tail=1\n'),
        'nested_child_first': ('builtin', nested.replace('(a,b,c)', '(c,b,a)') + ncall.replace('(11,22,(33,44))', '((33,44),22,11)')),
        'nested_shortage': ('builtin', nested + '___assertEqual(f4(),(11,2,()))\ntail=1\n'),
        'nested_missing_helper': ('empty', nested + ncall + 'tail=1\n'),
        'nested_wrong_helper': ('builtin', '___assertEqual=___assertRaises\n' + nested + ncall + 'tail=1\n'),
        'nested_cutoff': ('cutoff', nested + ncall + 'tail=1\n'),
        'nested_fault': ('builtin', nested.replace('(a,b,c)', '(a,c,c)') + 'f4(11,22,33)\ntail=1\n'),
        'nested_callback_returns': ('builtin', nested + '___assertRaises(TypeError,f4,11,22,33)\ntail=1\n'),
        'collector_default_environment': ('empty', prefixes[27].decode()),
        'collector_fixed': ('builtin', fixed + 'f4(11)\nf4(11,22)\nf4(11,22,33)\nf4(11,22,33,44)\n'),
        'collector_rest': ('builtin', rest + 'f4(11)\nf4(11,22,33,44)\nf4(11,22,33,44)\n'),
        'collector_alias': ('builtin', fixed + 'prior=f4\nf4=lambda a,b=90,*c:(a,b)\nprior(11)\nf4(11)\n'),
        'collector_missing_required': ('builtin', rest + 'f4()\ntail=1\n'),
        'collector_actual_first': ('builtin', rest + 'f4(11,22,absent)\ntail=1\n'),
        'collector_actual_before_arity': ('builtin', 'f4=lambda a,b,c=3,*d:d\nf4(absent)\ntail=1\n'),
        'collector_callee_first': ('builtin', rest + 'unknown(11,22,absent)\ntail=1\n'),
        'collector_nested_return': ('builtin', 'f4=lambda a,b=2,*c:(a,b,c)\nf4(11,22,33)\ntail=1\n'),
        'collector_cutoff': ('cutoff', rest + 'f4(11,22,33)\ntail=1\n'),
        'collector_bool_actual': ('builtin', rest + 'f4(11,22,True)\n'),
        'collector_computed_refused': ('builtin', 'f4=lambda a,b=1+1,*c:c\n'),
        'collector_keyword_refused': ('builtin', 'f4=lambda a,b=2,*c,d=4:c\n'),
        'f3_default_environment': ('empty', prefixes[23].decode()),
        'f3_cutoff': ('cutoff', all_saved + '___assertEqual(f3(),(1,2,3))\n'),
        'f3_wrong_class': ('builtin', all_saved + '___assertRaises(ValueError,f3,1,2,3,4)\n'),
        'f3_actual_before_arity': ('builtin', all_saved + '___assertRaises(TypeError,f3,1,2,3,absent)\n'),
        'f3_integer_actual_only': ('builtin', all_saved + '___assertRaises(TypeError,f3,True,2,3,4)\n'),
        'f3_gap': ('builtin', all_saved + 'marker=0\n___assertEqual(f3(),(1,2,3))\n'),
        'f3_eight': ('builtin', f'f3=lambda {parameters}:(a,e,h)\n___assertEqual(f3(),(1,5,8))\n'),
        'f3_nine_refused': ('builtin', f'f3=lambda {parameters},i=9:(a,e,i)\n'),
        'f3_computed_refused': ('builtin', 'f3=lambda a=1+1,b=2,c=3:(a,b,c)\n'),
        'f3_boolean_refused': ('builtin', 'f3=lambda a=True,b=2,c=3:(a,b,c)\n'),
        'f3_variadic': ('builtin', 'f3=lambda a=1,b=2,c=3,*d:(a,b,c)\nf3()\n'),
        'f3_annotated_refused': ('builtin', 'def f3(a:TypeError=1,b=2,c=3):\n return a\n'),
        'f3_def_alias': ('builtin', 'marker=0\ndef f3(a=1,b=2,c=3):\n global marker\n marker=a+b+c\n'
                         'prior=f3\ndef f3(a=11,b=22,c=33):\n global marker\n marker=a+b+c\nprior()\ntail=1\n'),
        'repeat': ('builtin', publish + call + call + call + 'tail=1\n'),
        'callback_then_tuple': ('builtin', publish + call + '___assertEqual(f2(11),(11,2,3))\n' + call),
        'recheck_type': ('builtin', publish + call + call.replace('TypeError', 'ValueError') + call),
        'recheck_actual': ('builtin', publish + call + call.replace('f2)', 'f2, missing)') + call),
        'after_write': ('builtin', publish + call + 'marker=0\n' + call),
        'after_rebind': ('builtin', 'other=lambda a,b=9,c=3:(a,b,c)\n' + publish + call + 'f2=other\n' + call),
        'superclass': ('builtin', publish + call.replace('TypeError', 'Exception') + 'tail=1\n'),
        'helper_alias': ('builtin', 'check=___assertRaises\n' + publish + call.replace('___assertRaises', 'check')),
        'wrong': ('builtin', publish + call.replace('TypeError', 'ValueError') + 'tail=1\n'),
        'returned': ('preamble', 'arg=11\n' + publish + call.replace('f2)', 'f2, arg)') + 'tail=1\n'),
        'excess': ('builtin', publish + call.replace('f2)', 'f2, 11, 22, 33, 44)')),
        'missing_type_first': ('builtin', publish + call.replace('TypeError', 'absent').replace('f2)', 'f2, missing)')),
        'missing_actual_first': ('builtin', publish + call.replace('f2)', 'f2, missing)')),
        'shadow_helper': ('builtin', '___assertRaises=42\n' + publish + call),
        'shadow_type': ('builtin', 'TypeError=ValueError\n' + publish + call),
        'shadow_type_unsupported': ('builtin', 'TypeError=42\n' + publish + call),
        'non_tuple_refused': ('builtin', 'f2=lambda a,b=2:a\n' + call),
        'gap_refused': ('builtin', publish + 'marker=0\n' + call),
        'cutoff': ('cutoff', publish + call.replace('f2)', 'f2, 11)')),
        'stale_control': ('builtin', 'other=lambda a,b=9,c=3:(a,b,c)\n' + publish + call),
    })
    stock, fixtures = {}, []
    for index, (tag, (profile, source)) in enumerate(cases.items()):
        stock[tag] = cpython(tag, profile, source, helpers)
        _, marker, code = PEER['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        fixtures.append(f'section\nopen Source\nprivate def src{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarize "{tag}" "{profile}" src{index}\nend\n')
    model = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, fixtures)
    args.output.write_text(json.dumps(dict(cpython=stock, lean=model), indent=2) + '\n')
    for tag, row in model.items():
        if tag.startswith(('f3_', 'collector_')) and tag.endswith('_refused'):
            assert 'parameterProfile' in row['compiler'], (tag, row)
        else:
            assert 'compiler' not in row and row['ordinary'] == row['finite'] and row['prefix_parity'], (tag, row)
    for p in ('builtin', 'preamble'):
        base, stock_base = model[f'{p}_16'], stock[f'{p}_16']
        expected = [[1, 2, 3], [11, 2, 3], [11, 22, 3], [11, 22, 33]]
        for n in range(17, 26):
            tag = f'{p}_{n}'
            row, observed = model[tag], stock[tag]
            completed, excess = min(4, max(0, n - 18)), n >= 23
            assert observed['error'] is None and tuple(observed['f3']) == (1, 2, 3)
            assert observed['entered'] == stock_base['entered'] + expected[:completed]
            assert observed['f3_callbacks'] == [False, False] + [True] * excess
            assert row['seeded'] == 'Except.ok ()' and row['ordinary']['detail']['completion'].endswith('.Completion.normal'), (tag, row)
            descriptor, finite, seeded = row['f3']
            assert descriptor == finite == seeded == model[f'{p}_17']['f3'][0]
            assert descriptor['arity'] == 3 and descriptor['values'] == [1, 2, 3]
            entries = [event[1]['descriptor'] for event in row['ordinary']['events'] if event[0] == 'enter']
            assert entries.count(descriptor['descriptor']) == completed
            assert row['seeded_heap'] == row['ordinary']['detail']['heap']
            cells = base['seeded_heap']['cells']
            assert row['seeded_heap']['cells'] == cells + expected[:completed]
            assert row['receipts'][:len(base['receipts'])] == base['receipts']
            receipts = row['receipts'][len(base['receipts']):]
            assert [r[0] for r in receipts] == ['f3', '___assertEqual'] * completed + ['___assertRaises'] * excess
            for i in range(completed):
                assert f'address := some {len(cells)+i},' in receipts[2*i][1]
            if excess:
                assert receipts[-1][2].endswith('.RuntimeError.positionalArity 3 4)')
                assert observed['raised'] == stock_base['raised'] + [['TypeError', '<lambda>() takes from 0 to 3 positional arguments but 4 were given']]
        for n in (26, 27):
            tag = f'{p}_{n}'
            row = model[tag]
            assert stock[tag]['error'] is None and stock[tag]['f4'] == (2,)
            assert row['seeded'] == 'Except.ok ()' and row['ordinary']['detail']['completion'].endswith('.Completion.normal')
            assert row['f4'][0] == row['f4'][1] == row['f4'][2]
            assert row['f4'][0]['values'] == [2] and row['f4'][0]['arity'] == 3 and row['f4'][0]['collector']
            assert row['receipts'] == model[f'{p}_25']['receipts'] and row['seeded_heap'] == model[f'{p}_25']['seeded_heap']
        published = model[f'{p}_27']
        for suffix in (28, 29, 30, 31, 'whole'):
            tag = f'{p}_{suffix}'
            row = model[tag]
            assert stock[tag]['error'] is None
            assert row['f4'] == published['f4']
            assert row['seeded'] == 'Except.ok ()' and row['ordinary']['detail']['completion'].endswith('.Completion.normal')
            assert row['ordinary']['detail']['heap'] == row['seeded_heap']
            count = 4 if suffix == 'whole' else suffix - 27
            cells = list(published['seeded_heap']['cells'])
            addresses = []
            for second, extra in [(2, []), (22, []), (22, [33]), (22, [33, 44])][:count]:
                child = len(cells) if extra else None
                if extra:
                    cells.append(extra)
                addresses.append(len(cells))
                cells.append([11, second, dict(address=child, items=extra)])
            assert row['seeded_heap']['cells'] == cells
            assert row['receipts'][:len(published['receipts'])] == published['receipts']
            receipts = row['receipts'][len(published['receipts']):]
            assert [r[0] for r in receipts] == ['f4', '___assertEqual'] * count + ['___assertRaises'] * (suffix == 'whole')
            events = row['ordinary']['events'][len(published['ordinary']['events']):]
            assert [e[1]['descriptor'] for e in events if e[0] == 'enter'] == [row['f4'][0]['descriptor']] * count
            for i, address in enumerate(addresses):
                child = cells[address][2]['address']
                assert f'address := some {address},' in receipts[2*i][1]
                assert ('intTuple none []' if child is None else f'intTuple (some {child})') in receipts[2*i][1]
                assert receipts[2*i+1][1].endswith('.Value.none)') and receipts[2*i+1][2] is None
            if suffix == 'whole':
                assert receipts[-1][2].endswith('.RuntimeError.positionalArity 1 0)')
                assert 'positionalArity 1 0' in events[-1][1] and events[-1][0] == 'complete'
                assert stock[tag]['raised'][-1] == ['TypeError', "<lambda>() missing 1 required positional argument: 'a'"]
        assert stock[f'{p}_whole']['collector_returns'] == [[(11, 2, ()), True], [(11, 22, ()), True],
                                                          [(11, 22, (33,)), True], [(11, 22, (33, 44)), True]]
    for tag in ('collector_fixed', 'collector_rest', 'collector_alias', 'f3_variadic'):
        row = model[tag]
        assert row['seeded'] == 'Except.ok ()' and row['ordinary']['detail']['completion'].endswith('.Completion.normal')
        assert stock[tag]['error'] is None and row['seeded_heap'] == row['ordinary']['detail']['heap']
    assert stock['collector_fixed']['entered'] == [[11, 2, ()], [11, 22, ()], [11, 22, (33,)], [11, 22, (33, 44)]]
    assert model['collector_fixed']['seeded_heap']['cells'] == [37, [11, 2], [11, 22], [33], [11, 22], [33, 44], [11, 22]]
    assert model['f3_variadic']['seeded_heap']['cells'] == [37, [1, 2, 3]]
    assert stock['collector_alias']['entered'] == [[11, 2, ()], [11, 90, ()]]
    assert model['collector_alias']['seeded_heap']['cells'] == [37, [11, 2], [11, 90]]
    assert [r[0] for r in model['collector_alias']['receipts']] == ['prior', 'f4']
    rest = model['collector_rest']
    assert rest['seeded_heap']['cells'] == [37, [33, 44], [33, 44]]
    assert stock['collector_rest']['collector_returns'] == [[(), True], [(33, 44), True], [(33, 44), True]]
    assert rest['receipts'][0][1].endswith('.Value.returnedTuple [])')
    for address, receipt in enumerate(rest['receipts'][1:], 1):
        assert f'address := some {address},' in receipt[1]
        assert f'address := some {address},' in [event[1] for event in rest['ordinary']['events'] if event[0] == 'complete'][address]
    for tag, error in [('collector_default_environment', 'nameError "___assertEqual"'),
                       ('collector_missing_required', 'positionalArity 1 0'),
                       ('collector_callee_first', 'nameError "unknown"'),
                       ('collector_actual_first', 'nameError "absent"'),
                       ('collector_actual_before_arity', 'nameError "absent"')]:
        row = model[tag]
        assert stock[tag]['error'][0] == ('TypeError' if 'Arity' in error else 'NameError') and not stock[tag]['entered']
        assert error in row['seeded'] and error in row['ordinary']['detail']['completion']
        assert row['seeded_heap']['cells'] == [37] and not row['tail']
        assert not any(r[2] for r in row['receipts']) and not any(e[0] == 'enter' for e in row['ordinary']['events'])
    direct = model['collector_nested_return']
    assert direct['seeded'] == 'Except.ok ()' and direct['tail']
    assert direct['seeded_heap']['cells'] == [37, [33], [11, 22, dict(address=1, items=[33])]]
    assert direct['seeded_heap'] == direct['ordinary']['detail']['heap']
    assert [r[0] for r in direct['receipts']] == ['f4']
    for tag, stop, cells in [('nested_fault', 'directCallFault', [37, [33]]),
                             ('collector_cutoff', 'directCallFuelExhausted', [37, [33]]),
                             ('nested_cutoff', 'directCallFuelExhausted', [37, [33, 44],
                                [11, 22, dict(address=1, items=[33, 44])]])]:
        row = model[tag]
        assert stock[tag]['error'] is None and stop in row['seeded'], (tag, row['seeded'])
        assert row['seeded_heap']['cells'] == cells and not row['receipts'] and not row['tail'], (tag, row)
    raw_fault = model['nested_fault']['ordinary']['detail']
    assert 'executorFault' in raw_fault['completion'] and 'unsupportedTupleElement' in raw_fault['completion']
    assert raw_fault['heap']['cells'] == [37, [33]] and not raw_fault['tail']
    paused = model['nested_cutoff']['nested_prefixes']
    assert any(step['detail']['heap']['cells'] == [37, [33, 44]] for step in paused)
    assert any(step['detail']['heap'] == model['nested_cutoff']['seeded_heap'] for step in paused)
    for tag, helper in [('nested_alias', 'check'), ('nested_child_first', '___assertEqual')]:
        row = model[tag]
        assert stock[tag]['error'] is None and row['seeded'] == 'Except.ok ()'
        assert [r[0] for r in row['receipts']] == ['f4', helper]
        assert row['seeded_heap'] == row['ordinary']['detail']['heap']
    mismatch = model['nested_unequal']
    actual, expected = (11, 22, (33, 44)), (11, 22, (44, 33))
    assert stock['nested_unequal']['error'] == ['AssertionError', (actual, expected)]
    assert mismatch['seeded_heap'] == mismatch['ordinary']['detail']['heap']
    assert mismatch['seeded_heap']['cells'] == [37, [33, 44], [11, 22, dict(address=1, items=[33, 44])]]
    assert [r[0] for r in mismatch['receipts']] == ['f4', '___assertEqual'] and not mismatch['tail']
    for result in [mismatch['ordinary']['detail']['completion'], mismatch['seeded'], mismatch['receipts'][-1][1]]:
        assert 'intTuple (some 1) [33, 44]' in result and 'intTuple none [44, 33]' in result, result
    for tag, error in [('nested_missing_helper', 'nameError "___assertEqual"'),
                       ('nested_shortage', 'positionalArity 1 0')]:
        row = model[tag]
        assert error in row['seeded'] and error in row['ordinary']['detail']['completion']
        assert all(r[0] != '___assertEqual' for r in row['receipts']) and not row['tail']
        assert row['seeded_heap']['cells'] == [37] and not any(e[0] == 'enter' for e in row['ordinary']['events'])
    assert stock['nested_missing_helper']['error'][0] == 'NameError'
    assert stock['nested_shortage']['error'][0] == 'TypeError'
    wrong = model['nested_wrong_helper']
    assert wrong['seeded'].endswith('.unsupported)') and not wrong['tail']
    assert all(r[0] != '___assertEqual' for r in wrong['receipts'])
    default = model['nested_default_environment']
    assert default['seeded'] == model['collector_default_environment']['seeded']
    assert default['seeded_heap'] == model['collector_default_environment']['seeded_heap'] and not default['receipts']
    returned = model['nested_callback_returns']
    assert stock['nested_callback_returns']['error'] == ['AssertionError', 'did not raise exception']
    assert returned['seeded_heap'] == direct['seeded_heap'] == returned['ordinary']['detail']['heap']
    assert 'assertionError' in returned['seeded'] and not returned['tail']
    assert [r[0] for r in returned['receipts']] == ['___assertRaises'] and returned['receipts'][0][2] is None
    assert model['collector_bool_actual']['seeded'].endswith('.ModuleFailure.unsupported)')
    assert stock['collector_bool_actual']['error'] is None
    wide = model['f3_eight']
    assert wide['seeded'] == 'Except.ok ()' and stock['f3_eight']['error'] is None
    assert wide['f3'][0] == wide['f3'][1] == wide['f3'][2] and wide['f3'][0]['values'] == list(range(1, 9))
    assert stock['f3_eight']['entered'] == [list(range(1, 9))] and wide['seeded_heap']['cells'] == [37, [1, 5, 8]]
    alias = model['f3_def_alias']
    assert alias['seeded'] == 'Except.ok ()' and alias['tail'] and stock['f3_def_alias']['error'] is None
    assert alias['marker'] == alias['ordinary']['detail']['marker'] == stock['f3_def_alias']['marker'] == 6
    assert alias['f3'][0]['values'] == [11, 22, 33] and [r[0] for r in alias['receipts']] == ['prior']
    assert stock['f3_def_alias']['entered'] == [[1, 2, 3]]
    for tag, expected_error, cpython_error in [('f3_wrong_class', 'positionalArity 3 4', 'TypeError'),
                                               ('f3_actual_before_arity', 'nameError "absent"', 'NameError'),
                                               ('f3_default_environment', 'nameError "___assertEqual"', 'NameError')]:
        row = model[tag]
        assert stock[tag]['error'][0] == cpython_error and expected_error in row['seeded']
        assert expected_error in row['ordinary']['detail']['completion']
        assert not any(receipt[2] for receipt in row['receipts'])
    for tag in ('f3_gap', 'f3_integer_actual_only'):
        assert stock[tag]['error'] is None and model[tag]['seeded'].endswith('.unsupported)')
    cut = model['f3_cutoff']
    assert cut['seeded'].endswith('.directCallFuelExhausted)') and not cut['receipts']
    assert cut['seeded_heap'] == cut['ordinary']['detail']['heap'] and cut['seeded_heap']['cells'] == [37, [1, 2, 3]]
    assert cut['f3'][2] == cut['f3'][0]
    assert cut['ordinary']['detail']['completion'].endswith('.Completion.normal') and stock['f3_cutoff']['error'] is None
    for p in ('builtin', 'preamble'):
        once = model[p]
        for n in (14, 15, 16):
            tag = f'{p}_{n}'
            row = model[tag]
            assert stock[tag]['error'] is None and stock[tag]['callbacks'] == [[True, []], [True, [11, 22, 33, 44]]]
            assert stock[tag]['raised'] == stock[p]['raised'] + [
                ['TypeError', '<lambda>() takes from 1 to 3 positional arguments but 4 were given']]
            assert row['ordinary']['detail']['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()'
            assert row['seeded_heap'] == once['seeded_heap'] and row['receipts'][:-1] == once['receipts']
            assert row['receipts'][-1][0] == '___assertRaises' and row['receipts'][-1][1].endswith('.Value.none)')
            assert row['receipts'][-1][2].endswith('.RuntimeError.positionalArity 3 4)')
    assert model['repeat']['carry_boundary'] and model['repeat']['tail'] and stock['repeat']['tail']
    for tag, count in [('repeat', 3), ('callback_then_tuple', 2)]:
        assert model[tag]['seeded'] == 'Except.ok ()' and model[tag]['ordinary']['detail']['completion'].endswith('.Completion.normal')
        assert len([r for r in model[tag]['receipts'] if r[2]]) == len(stock[tag]['raised']) == count
    for tag in ('after_write', 'after_rebind'):
        assert stock[tag]['error'] is None and model[tag]['seeded'].endswith('.unsupported)')
        assert len([r for r in model[tag]['receipts'] if r[2]]) == 1
        assert 'unsupportedPreparedCall' in model[tag]['ordinary']['detail']['completion']
    for tag, error in [('recheck_type', 'positionalArity 1 0'), ('recheck_actual', 'nameError "missing"')]:
        assert error in model[tag]['ordinary']['detail']['completion'] and error in model[tag]['seeded']
        assert len([r for r in model[tag]['receipts'] if r[2]]) == 1
    for tag in ('builtin', 'preamble', 'superclass', 'helper_alias', 'excess', 'stale_control'):
        row = model[tag]
        assert row['ordinary']['detail']['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()'
        assert stock[tag]['error'] is None and stock[tag]['callbacks'][-1][0]
        assert row['live_prefixes'] and row['receipts'][-1][0] == ('check' if tag == 'helper_alias' else '___assertRaises')
        assert row['receipts'][-1][1].endswith('.Value.none)')
        arity = '3 4' if tag == 'excess' else '1 0'
        assert row['receipts'][-1][2].endswith(f'.RuntimeError.positionalArity {arity})'), (tag, row)
        assert stock[tag]['raised'][-1][0] == 'TypeError'
        assert row['ordinary']['detail']['heap'] == row['seeded_heap']
    for tag in ('builtin', 'preamble'):
        row = model[tag]
        assert stock[tag]['raised'] == [['TypeError', "<lambda>() missing 1 required positional argument: 'a'"]]
        assert stock[tag]['entered'][-3:] == [[11, 2, 3], [11, 22, 3], [11, 22, 33]]
        assert row['seeded_heap']['cells'] == [37, [11, 2, 3], [11, 22, 3], [11, 22, 33]]
        assert len(row['receipts']) == 11
        assert sum(event[0] == 'enter' for event in row['ordinary']['events']) == 5
    assert model['stale_control']['stale_rejected']
    for tag in ('wrong', 'shadow_type'):
        row = model[tag]
        assert stock[tag]['same_error'] and stock[tag]['error'][0] == 'TypeError'
        assert '.RuntimeError.positionalArity 1 0' in row['seeded'] and '.RuntimeError.positionalArity 1 0' in row['ordinary']['detail']['completion']
        assert row['receipts'][-1][2] is None and not row['tail']
    row = model['returned']
    assert stock['returned']['error'] == ['AssertionError', DIAGNOSTIC] and stock['returned']['entered'] == [[11, 2, 3]]
    assert DIAGNOSTIC in row['seeded'] and row['ordinary']['detail']['assertion'] == [ord(c) for c in DIAGNOSTIC]
    assert row['seeded_heap']['cells'] == [37, [11, 2, 3]] == row['ordinary']['detail']['heap']['cells']
    assert row['receipts'][-1][2] is None and not row['tail']
    for tag, name in [('empty', '___assertEqual'), ('helpers_only', 'TypeError'),
                      ('missing_type_first', 'absent'), ('missing_actual_first', 'missing')]:
        row = model[tag]
        assert stock[tag]['error'] == ['NameError', f"name '{name}' is not defined"] and not stock[tag]['callbacks']
        assert f'.RuntimeError.nameError "{name}"' in row['seeded'] and f'.RuntimeError.nameError "{name}"' in row['ordinary']['detail']['completion']
        assert all(receipt[0] != '___assertRaises' for receipt in row['receipts'])
    assert 'notCallable' in model['shadow_helper']['seeded'] and stock['shadow_helper']['error'][0] == 'TypeError'
    for tag in ('shadow_type_unsupported', 'non_tuple_refused', 'gap_refused'):
        assert model[tag]['seeded'].endswith('.unsupported)') and not model[tag]['live_prefixes'], (tag, model[tag])
    assert model['cutoff']['seeded'].endswith('.callbackFuelExhausted)') and not model['cutoff']['receipts']
    assert stock['cutoff']['error'] == ['AssertionError', DIAGNOSTIC]
    print(f'checked {len(model)} cases against CPython {sys.version.split()[0]}')


if __name__ == '__main__':
    main()
