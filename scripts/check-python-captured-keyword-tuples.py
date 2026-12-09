#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check closed keyword calls using the captured dictionary, not ambient builtins."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PRIOR = runpy.run_path(str(ROOT / 'scripts/check-python-integer-keyword-tuples.py'))
PEER = PRIOR['PEER']
SETUP = PRIOR['DEFINE']
CALL = '___assertEqual(f(c=-9, a=5), (5, 2, -9))\n'
CONTROLS = {
    'capture_missing': ('builtin', SETUP + CALL + 'tail = 1\n'),
    'present_not_helper': ('nonhelper', SETUP + CALL + 'tail = 1\n'),
    'present_unprojectable': ('unprojectable', SETUP + CALL + 'tail = 1\n'),
    'global_wins': ('global_wins', SETUP + CALL + 'tail = 1\n'),
    'shadow_global': ('preamble', '___assertEqual = 1\n' + SETUP + CALL + 'tail = 1\n'),
    'wrong_capture': ('invalid', SETUP + CALL + 'tail = 1\n'),
    'nonadjacent': ('preamble', SETUP + 'marker = 5\n' + CALL + 'tail = 1\n'),
    'wrong_callee': ('preamble', 'g = 42\n' + SETUP + '___assertEqual(g(a=1), (1, 2, 3))\n'),
    'outer_before_inner': ('builtin', SETUP + '___assertEqual(absent(a=1), (1, 2, 3))\n'),
    'absent_inner': ('preamble', SETUP + '___assertEqual(absent(a=1), (1, 2, 3))\n'),
    'duplicate': ('preamble', SETUP + '___assertEqual(f(1, a=5), (5, 2, 3))\n'),
    'unequal': ('preamble', SETUP + CALL.replace('(5, 2, -9)', '(5, 2, 0)') + 'tail = 1\n'),
    'cutoff': ('preamble', SETUP + CALL + 'tail = 1\n'),
    'no_positional_widening': ('preamble', SETUP + '___assertEqual(f(5), (5, 2, 3))\n'),
    'no_body_widening': ('preamble', SETUP.replace('(a, b, c)', 'a') + CALL),
}
LEAN = PEER['LEAN'].split('open Core.Module.SeededCall (Namespace Bindings)', 1)[0] + r'''
open Core.Module.SeededCall (Namespace Bindings)

private def captureKey (name : String) : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)

private def observe (tag profile : String) (source : Source.Module) : IO Unit := do
  let result := match compile source with
    | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
    | .ok compiled =>
      let (_, heap) := Core.Closure.Heap.empty.allocate (.int 37)
      let captured : List Core.Module.Dictionary.NamespaceEntry :=
        [(captureKey "__name__", .atom (.text (Core.Text.ofString "builtins"))), (captureKey "__build_class__", .buildClass)]
      let entries := if profile == "nonhelper" || profile == "global_wins" then
          (captureKey "___assertEqual", .atom (.int 42)) :: captured
        else if profile == "unprojectable" then (captureKey "___assertEqual", .buildClass) :: captured
        else captured
      let (identity, heap) := heap.allocate (Core.Closure.namespaceDictionaryData entries)
      let helpers : Bindings := [("___assertEqual", .helper .assertEqual),
        ("___assertRaises", .helper (.assertRaises (.text "did not raise exception")))]
      let inGlobals := profile == "preamble" || profile == "global_wins" || profile == "invalid"
      let base : Namespace := if inGlobals then ⟨helpers, []⟩ else ⟨[], helpers⟩
      let space := Seeded.linkedClassSeed base (Core.Text.ofString "__main__")
      let address := if profile == "invalid" then 0 else identity.address
      let run := Seeded.runWithFrameBuiltins space compiled heap ⟨address⟩ (if tag == "cutoff" then 2 else 512)
      let globals := ["marker", "tail"].map fun name =>
        (name, ((run.residual.lookupGlobal name).bind Seeded.ordinaryValue?).elim Json.null viewValue)
      Json.mkObj [("completion", toJson (reprStr run.completion)), ("globals", Json.mkObj globals),
        ("heap", viewHeap run.heap), ("capture_unchanged", toJson (run.heap.namespaceDictionaryEntries? ⟨identity.address⟩ == some entries)),
        ("receipts", toJson (run.calls.map fun call => Json.arr #[toJson call.callee,
          toJson (reprStr call.observation.result), toJson (call.observation.caught.map reprStr)]))]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", result)]).compress)
'''


def execute(tag, profile, source, helpers):
    from builtins import __build_class__

    capture = {'__name__': 'builtins', '__build_class__': __build_class__}
    if profile in ('nonhelper', 'global_wins'):
        capture['___assertEqual'] = 42
    elif profile == 'unprojectable':
        capture['___assertEqual'] = __build_class__
    env = {'__builtins__': capture, '__name__': '__main__'}
    if profile in ('preamble', 'global_wins', 'invalid'):
        env.update(helpers)
    returns, exceptions = [], []

    def trace(frame, event, arg):
        if frame.f_code.co_filename == tag:
            if event == 'return' and frame.f_code.co_name == 'f':
                returns.append(list(arg) if type(arg) is tuple else arg)
            elif event == 'exception' and frame.f_code.co_name == '<module>':
                exceptions.append(type(arg[1]).__name__)
        return trace

    prior, error = sys.gettrace(), None
    try:
        sys.settrace(trace)
        exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), env)
    except Exception as exc:
        error = [type(exc).__name__, *exc.args]
    finally:
        sys.settrace(prior)
    return dict(error=error, returned=returns, exceptions=exceptions,
                globals={name: env.get(name) for name in ('marker', 'tail')})


def observe(upstream):
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](upstream)
    cases, hashes, snippets = dict(CONTROLS), {}, []
    for pin, digest in PRIOR['PINS'].items():
        raw = (upstream / PRIOR['BASE'] / pin).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest, pin
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines) + 1):
            prefix = b''.join(lines[:n])
            tag = f'{pin}:{n}'
            hashes[tag] = hashlib.sha256(prefix).hexdigest()
            try:
                compile(prefix, tag, 'exec', dont_inherit=True, optimize=0)
            except SyntaxError:
                continue
            for profile in ('builtin', 'preamble'):
                cases[f'{tag}:{profile}'] = (profile, prefix.decode())
    model, stock = {}, {}
    for i, (tag, (profile, source)) in enumerate(cases.items()):
        stock[tag] = execute(tag, profile, source, helpers)
        _, marker, lean = PEER['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + lean.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "{profile}" p{i}\nend')
    replay = PEER['REPLAY']
    for i in range(0, len(snippets), 24):
        model.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + LEAN, snippets[i:i + 24]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=stock, lean=model)


def check(report):
    refused = {'present_not_helper', 'present_unprojectable', 'shadow_global', 'wrong_capture',
               'nonadjacent', 'wrong_callee', 'duplicate', 'no_body_widening'}
    for tag, cp in report['cpython'].items():
        row = report['lean'][tag]
        done, cells, calls = row['completion'], row['heap']['cells'], row['receipts']
        assert row['capture_unchanged'] and cells[0] == 37 and not row['heap']['writes'], tag
        assert row['globals']['marker'] == cp['globals']['marker'], tag
        # The historical no_positional_widening fixture now exercises the
        # checked positional sibling route and must match CPython below.
        if tag in refused:
            assert done.endswith('.unsupported)') and len(cells) == 2 and not calls, tag
            assert row['globals']['tail'] is None, tag
        elif tag == 'cutoff':
            assert done.endswith('.directCallFuelExhausted)') and not calls, tag
            assert cells[2:] == cp['returned'] == [[5, 2, -9]] and row['globals']['tail'] is None, tag
        else:
            assert row['globals'] == cp['globals'] and cells[2:] == cp['returned'], tag
            assert [r[0] for r in calls] == ['f', '___assertEqual'] * len(cp['returned']), tag
            assert all('Except.ok' in r[1] and r[2] is None for r in calls[::2]), tag
            if cp['error'] is None:
                assert done == 'Except.ok ()' and all('Except.ok' in r[1] for r in calls), tag
            elif cp['error'][0] == 'NameError':
                absent = 'absent' if tag == 'absent_inner' else '___assertEqual'
                assert f'nameError "{absent}"' in done and not calls, tag
            else:
                assert tag == 'unequal' and cp['error'][0] == 'AssertionError', tag
                assert 'assertionTuplePair' in done and 'assertionError' in calls[-1][1], tag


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
    print(f'{len(report["lean"])} captured-frame observations, {len(report["hashes"])} physical-prefix hashes')


if __name__ == '__main__':
    main()
