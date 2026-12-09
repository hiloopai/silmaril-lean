#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Matched linked name += / -= and the remaining boundaries of the original pins."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-literal-default-tuple-lambda.py'))
REPLAY = PEER['REPLAY']
BASE = 'tests/python/programs/original/lambda-py/'
PINS = {
    'python-reference/scope/nonlocal-function': '70fa874f3fb2d79c9da3396499f563698a8feaa494b7f92af2f778e5f4e70541',
    'python-reference/scope/nonlocal-function-vardef': 'a06863ab9b3eeae0ab70107623ac69848b3e5cca40ed8f21a6f9ce1975088acb',
    'python-reference/scope/nonlocal-function-vardef-shadow': 'fa08bfea331551db0b99429326a1976ff271a471269125bd45d9f268e78aaf9a',
    'python-reference/scope/nonlocal-function-vardef-unbound': '68ce86fddc4cd1d5139f4082b0b418d8a7d3f6dd3e85cdea1295501ebf1fcc63',
    'python-reference/scope/nested-nonlocal': '5208aa77413c66f8f3c7aac185db96739e674850fe0076c8583045c3f05551f0',
    'python-reference/scope/unboundlocal-augassign': 'df28359c7bdb45a08b4e2d31a9a07a391bb480eb45ee70297be68aaf6ef98e0d',
    'python-reference/types/test-add-with-funcs': 'f81707aafaac1395bd7b1e2df5f7d8997a324974ca2a06e72c6c77b91044ff6c',
    'scope/unboundlocal-augassign': '820b44ba3d936718608a9b06602851c55ee096cae068f9f2fe4e19fc213a1dfe',
}
NAMES = ('global_x', 'marker', 'x', 'tail', 'f', 'inc', 'dec', 'g', 'h')
LEAN = PEER['LEAN'].split('private def finiteHeap', 1)[0] + r'''
open Core.Module.SeededCall (Namespace Bindings)

private def supplied (profile : String) : Namespace :=
  let kinds : Bindings := [("UnboundLocalError", .exceptionClass .unboundLocalError),
    ("NameError", .exceptionClass .nameError)]
  let helpers : Bindings := [("___assertEqual", .helper .assertEqual),
    ("___assertRaises", .helper (.assertRaises (.text "did not raise exception")))]
  if profile == "builtin" then ⟨[], kinds ++ helpers⟩
  else if profile == "preamble" then ⟨helpers, kinds⟩ else .empty

private def bindingView : Option Core.Closure.Value → Json
  | some value => viewValue value
  | none => Json.null

private def names := ["global_x", "marker", "x", "tail", "f", "inc", "dec", "g", "h"]

private def outcome {scope : Source.Scope} (result : List Core.Closure.Executor.Event × State scope) : Json :=
  let (events, state) := result
  let enters := events.filterMap fun | .enter (.function fn) => some fn.code.key | _ => none
  match state with
  | .finished reached completion => Json.mkObj [("completion", toJson (reprStr completion)),
      ("heap", viewHeap reached.heap), ("globals", Json.mkObj (names.map fun n => (n, bindingView (reached.globals n)))),
      ("enters", toJson enters)]
  | _ => Json.null

private def observe (tag profile : String) (source : Source.Module) : IO Unit := do
  let result := match compile source with
    | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
    | .ok compiled =>
      let (_, heap) := Core.Closure.Heap.empty.allocate (.int 37)
      let space := supplied profile
      let initial := State.ready (Seeded.callbackSession space heap) compiled.instructions
      let rows := compiled.entries.zipIdx.foldl (fun (rows : CodeRows) (entry, key) => rows.insert key entry) ∅
      let run := Seeded.run space compiled heap (if profile == "cutoff" then 2 else 512)
      let runPrefixView := fun n => outcome (runPrefix compiled.table n initial)
      let finitePrefixView := fun n => outcome (runPrefixFinite rows n initial)
      Json.mkObj [("ordinary", runPrefixView 512), ("finite", finitePrefixView 512),
        ("prefix_parity", toJson ((List.range 64).all fun i => runPrefixView i == finitePrefixView i)),
        ("seeded", toJson (reprStr run.completion)), ("heap", viewHeap run.heap),
        ("globals", Json.mkObj (names.map fun n => (n, bindingView ((run.residual.lookupGlobal n).bind Seeded.ordinaryValue?)))),
        ("receipts", toJson (run.calls.map fun call => Json.arr #[toJson call.callee,
          toJson (reprStr call.observation.result), toJson (call.observation.caught.map reprStr)]))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", result)]).compress)
'''


def stock(tag, profile, source, helpers):
    kinds = {'UnboundLocalError': UnboundLocalError, 'NameError': NameError}
    env = {'__builtins__': kinds if profile in ('builtin', 'preamble') else {}}
    if profile in ('builtin', 'preamble'):
        (kinds if profile == 'builtin' else env).update(helpers)
    entries, returns, caught = [], [], []

    def trace(frame, event, detail):
        if frame.f_code.co_filename == tag and frame.f_code.co_name != '<module>':
            if event == 'call':
                entries.append(frame.f_code.co_name)
            elif event == 'return' and type(detail) is int:
                returns.append([frame.f_code.co_name, detail])
        elif frame.f_code is helpers['___assertRaises'].__code__ and event == 'exception':
            caught.append(type(detail[1]).__name__)
        return trace

    previous, error = sys.gettrace(), None
    try:
        sys.settrace(trace)
        exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), env)
    except Exception as exc:
        error = [type(exc).__name__, *exc.args]
    finally:
        sys.settrace(previous)
    functions = {n: [cell.cell_contents for cell in env[n].__closure__ or ()]
                 for n in NAMES if n in env and callable(env[n]) and
                 all(type(cell.cell_contents) is int for cell in env[n].__closure__ or ())}
    return dict(error=error, entries=entries, returns=returns, caught=caught, functions=functions,
                globals={n: env[n] for n in NAMES if n in env and type(env[n]) is int})


def observe(upstream):
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](upstream)
    cases, hashes = {}, {}
    for key, digest in PINS.items():
        raw = (upstream / (BASE + key + '.py')).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest, key
        for n, _ in enumerate(lines := raw.splitlines(keepends=True), 1):
            prefix = b''.join(lines[:n])
            tag = f'{key}:{n}'
            hashes[tag] = hashlib.sha256(prefix).hexdigest()
            try:
                ast.parse(prefix)
            except SyntaxError:
                continue
            for profile in ('empty', 'builtin', 'preamble'):
                cases[f'{tag}:{profile}'] = (profile, prefix.decode('ascii'))
    linked = 'def f():\n global marker\n marker += -2\n marker -= -5\n'
    cases.update({
        'global': ('empty', 'marker=7\n' + linked + 'f()\ntail=1\n'),
        'local_and_nonlocal': ('empty', 'def f():\n x=2\n def g():\n  nonlocal x\n  x-=1\n'
            '  return x\n x+=3\n return g\nh=f()\nh()\ntail=1\n'),
        'local_shadow': ('empty', 'x=8\ndef f(x):\n x += 1\n return x\nf(2)\n'),
        'right_and_self': ('empty', 'marker=6\nx=7\ndef f():\n global marker\n marker+=x\n marker-=marker\nf()\n'),
        'unbound_local': ('empty', 'x=8\ndef f():\n x += absent\nf()\ntail=1\n'),
        'unbound_global': ('empty', 'def f():\n global marker\n marker += absent\nf()\ntail=1\n'),
        'right_before_tag': ('empty', 'marker=True\ndef f():\n global marker\n marker += absent\nf()\ntail=1\n'),
        'bad_left_tag': ('empty', 'marker=True\ndef f():\n global marker\n marker += 1\nf()\ntail=1\n'),
        'bad_right_tag': ('empty', 'marker=8\nx=True\ndef f():\n global marker\n marker += x\nf()\ntail=1\n'),
        'prior_write': ('empty', 'marker=7\ndef f():\n global marker\n marker += 2\n marker += absent\nf()\ntail=1\n'),
        'cutoff': ('cutoff', 'marker=7\n' + linked + 'f()\ntail=1\n'),
        'refuse_computed': ('empty', 'marker=7\n'+linked.replace('+= -2','+= 1+1')+'f()\n'),
        'refuse_other_operator': ('empty', 'def f(x):\n x*=2\nf(3)\n'),
        'refuse_attribute': ('empty', 'def f(x):\n x.y+=1\n'),
        'refuse_index': ('empty', 'def f(x):\n x[0]+=1\n'),
        'refuse_nested_suite': ('empty', 'def f(x):\n if x:\n  x+=1\n'),
    })
    stock_rows, intake, model, snippets = {}, {}, {}, []
    for index, (tag, (profile, source)) in enumerate(cases.items()):
        stock_rows[tag] = stock(tag, profile, source, helpers)
        tree = ast.parse(source)
        try:
            _, marker, code = PEER['EMIT'](tree, source).partition('public def pythonSource')
        except ValueError as error:
            intake[tag] = str(error)
            continue
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def probe{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "{profile}" probe{index}\nend\n')
    for i in range(0, len(snippets), 32):
        model.update(REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets[i:i+32]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=stock_rows, intake=intake, lean=model)


def check(report):
    stock, model = report['cpython'], report['lean']
    for tag, row in model.items():
        if 'compiler' not in row:
            assert row['ordinary'] == row['finite'] and row['prefix_parity'], tag
    assert set(report['intake']) == {'refuse_other_operator', 'refuse_attribute', 'refuse_index', 'refuse_nested_suite'}
    assert 'expressionShape' in model['refuse_computed']['compiler']

    def matched(tag, failure=None):
        row, reference = model[tag], stock[tag]
        reached = row['ordinary']
        if failure is None:
            assert reference['error'] is None and reached['completion'].endswith('.Completion.normal'), tag
            assert row['seeded'] == 'Except.ok ()', tag
        else:
            assert reference['error'] is not None and failure in reached['completion'] and failure in row['seeded'], tag
        assert reached['heap'] == row['heap'], tag
        assert len(reached['enters']) == len(reference['entries']), tag
        for name in ('global_x', 'marker', 'x', 'tail'):
            assert row['globals'][name] == reached['globals'][name] == reference['globals'].get(name), tag
        return row

    base = 'python-reference/scope/'
    tuple_cell = 'Silmaril.Languages.Python.Core.Closure.Value.closureTupleData [{ address := 1 }]'
    completed = {
        'nonlocal-function:16': (0, 2, ['f', 'inc', 'inc', 'dec', 'dec']),
        'nonlocal-function-vardef:17': (0, 2, ['f', 'inc', 'inc', 'dec', 'dec']),
        'nonlocal-function-vardef-shadow:18': (3, 1, ['f', 'inc', 'inc', 'dec', 'dec', 'inc']),
        'nested-nonlocal:14': (3, 2, ['f', 'g', 'h']),
    }
    for profile in ('builtin', 'preamble'):
        for pin, (cell, tuples, entries) in completed.items():
            tag = f'{base}{pin}:{profile}'
            row = matched(tag)
            assert row['heap'] == {'cells': [37, cell] + [tuple_cell] * tuples, 'writes': []}, tag
            receipts = row['receipts']
            assert [r[0] for r in receipts if r[0] != '___assertEqual'] == entries == stock[tag]['entries'], tag
            assert all(r[2] is None for r in receipts), tag
            returns = [[name, int(observed.split('.Value.int ')[1][:-1])] for name, observed, _ in receipts
                       if '.Value.int ' in observed and observed.startswith('Except.ok')]
            assert returns == stock[tag]['returns'], tag
            for fn, contents in stock[tag]['functions'].items():
                if contents:
                    assert contents == [cell] and 'captures := #v[{ address := 1 }]' in row['globals'][fn]['descriptor'], tag

        tag = f'{base}nonlocal-function-vardef-unbound:16:{profile}'
        row = matched(tag, 'unboundLocal 0')
        assert stock[tag]['error'][0] == 'UnboundLocalError'
        assert row['heap']['cells'] == [37, 2, tuple_cell]
        assert [item[0] for item in row['receipts']] == ['f', 'inc', '___assertEqual', 'inc', '___assertEqual', 'dec']
        assert 'unboundLocal 0' in row['receipts'][-1][1] and row['receipts'][-1][2] is None
        for pin in (f'{base}unboundlocal-augassign:9', 'scope/unboundlocal-augassign:6'):
            tag = f'{pin}:{profile}'
            row = model[tag]
            assert stock[tag]['error'] is None and stock[tag]['caught'] == ['UnboundLocalError']
            assert row['ordinary']['completion'].endswith('.Completion.scalarProfile') and row['seeded'] == 'Except.ok ()'
            assert row['heap'] == {'cells': [37], 'writes': []} and row['globals']['global_x'] == 1
            assert len(row['receipts']) == 1 and row['receipts'][0][0] == '___assertRaises'
            assert 'unboundLocal 0' in row['receipts'][0][2]
        later = model[f'python-reference/types/test-add-with-funcs:16:{profile}']
        assert 'expressionProfile' in later['compiler']
        matched(f'python-reference/types/test-add-with-funcs:10:{profile}')

    for pin in completed:
        tag = f'{base}{pin}:empty'
        assert stock[tag]['error'] == ['NameError', "name '___assertEqual' is not defined"]
        row = matched(tag, 'nameError "___assertEqual"')
        assert [r[0] for r in row['receipts']] == (['f', 'g'] if pin.startswith('nested-') else ['f'])

    for tag in ('global', 'right_and_self'):
        matched(tag)
    assert model['global']['globals']['marker'] == 10 and model['right_and_self']['globals']['marker'] == 0
    for tag, target, cells in (('local_and_nonlocal', 'h', [37, 5, tuple_cell]), ('local_shadow', 'f', [37])):
        row = model[tag]
        assert stock[tag]['error'] is None and row['ordinary']['completion'].endswith('.Completion.normal'), tag
        assert len(row['ordinary']['enters']) == len(stock[tag]['entries']), tag
        assert row['heap']['cells'] == cells and row['seeded'].endswith('.ModuleFailure.unsupported)'), tag
        assert row['receipts'][-1][0] == target and 'unsupported' in row['receipts'][-1][1], tag
    assert model['local_and_nonlocal']['ordinary']['heap']['cells'] == [37, 4, tuple_cell]
    assert model['local_shadow']['ordinary']['globals']['x'] == stock['local_shadow']['globals']['x'] == 8
    for tag, failure in {'unbound_local': 'unboundLocal 0', 'unbound_global': 'nameError "marker"',
                         'right_before_tag': 'nameError "absent"', 'prior_write': 'nameError "absent"'}.items():
        row = model[tag]
        assert failure in row['ordinary']['completion'] and failure in row['seeded'], tag
        assert row['globals']['tail'] is None and row['heap'] == {'cells': [37], 'writes': []}, tag
        assert row['ordinary']['heap'] == row['heap'] and row['ordinary']['globals'] == row['globals'], tag
    assert stock['unbound_local']['error'][0] == 'UnboundLocalError' and model['unbound_local']['globals']['x'] == 8
    assert stock['unbound_global']['error'] == ['NameError', "name 'marker' is not defined"]
    assert stock['right_before_tag']['error'] == stock['prior_write']['error'] == ['NameError', "name 'absent' is not defined"]
    assert stock['prior_write']['globals']['marker'] == model['prior_write']['globals']['marker'] == 9
    for tag in ('bad_left_tag', 'bad_right_tag'):
        row = model[tag]
        assert stock[tag]['error'] is None and 'unsupportedAugmentedAssignment' in row['ordinary']['completion']
        assert 'directCallFault' in row['seeded'] and 'unsupportedAugmentedAssignment' in row['seeded']
        assert not row['receipts'] and row['globals']['tail'] is None
        assert row['ordinary']['heap'] == row['heap'] == {'cells': [37], 'writes': []}
    assert model['bad_left_tag']['globals']['marker'].endswith('.Value.bool true')
    assert model['bad_right_tag']['globals']['marker'] == 8
    cutoff = model['cutoff']
    assert 'directCallFuelExhausted' in cutoff['seeded'] and not cutoff['receipts'] and cutoff['globals']['tail'] is None
    assert cutoff['heap'] == {'cells': [37], 'writes': []} and cutoff['globals']['marker'] == 5


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    result = observe(args.upstream)
    args.output.write_text(json.dumps(result, indent=2) + '\n')
    check(result)
    print(f"Passed {len(result['cpython'])} CPython 3.13.5 observations")


if __name__ == '__main__':
    main()
