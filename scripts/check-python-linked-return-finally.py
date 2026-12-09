#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Pinned linked returns across finally, matched to empty CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-linked-name-augment.py'))
PREFIX = 'tests/python/programs/original/k-python/programs/'
PINS = {
    'testfuncfinally2.py': '7c2fa8ca5af10733a5e7c4874dbb84c2b4c4565d216eb6678d2e327e816a0f6c',
    'testfuncfinally3.py': 'd8d4e6aa8da43cfb903d32061497da17a475e5563dd60fba3633ec9ac9f5541b',
}
NAMES = ('x', 'marker', 'tail')
CONTROLS = {
    'saved_global_before_cleanup': 'x=3\ndef f():\n    global x\n    try:\n        x=5\n        return x\n    finally:\n        x=8\nassert f() == 5\nassert x == 8\n',
    'saved_fast_local_shadows_global': 'x=3\ndef f():\n    x=5\n    try:\n        return x\n    finally:\n        x=8\nassert f() == 5\nassert x == 3\n',
    'same_captured_slot': 'x=3\ndef f():\n    x=5\n    def g():\n        nonlocal x\n        try:\n            return x\n        finally:\n            x=8\n    assert g() == 5\n    assert x == 8\n    return x\nassert f() == 8\nassert x == 3\n',
    'normal_body_then_cleanup_then_tail': 'def f():\n    global marker\n    try:\n        x=5\n    finally:\n        marker=x\n    return x\nassert f() == 5\nassert marker == 5\n',
    'cleanup_return_overrides_failure': 'def f():\n    global marker\n    try:\n        marker=4\n        assert False\n    finally:\n        marker=8\n        return 7\nassert f() == 7\nassert marker == 8\n',
    'cleanup_error_overrides_return': 'def f():\n    global marker\n    try:\n        return 5\n    finally:\n        marker=8\n        assert False\nf()\ntail=1\n',
    'cleanup_error_overrides_pending_raise': 'def f():\n    global marker\n    try:\n        return absent_body\n    finally:\n        marker=8\n        return absent_cleanup\nf()\ntail=1\n',
    'return_operand_error_survives_cleanup': 'def f():\n    global marker\n    try:\n        return absent_body\n    finally:\n        marker=8\nf()\ntail=1\n',
    'undefined_fast_local_not_repaired_by_cleanup': 'x=3\ndef f():\n    global marker\n    try:\n        return x\n    finally:\n        x=8\n        marker=x\nf()\n',
    'cleanup_reraise_reads_active_error': 'def f():\n    global marker\n    try:\n        return absent_body\n    finally:\n        marker=8\n        raise\nf()\n',
    'cleanup_reraise_without_active_error': 'def f():\n    global marker\n    try:\n        return 5\n    finally:\n        marker=8\n        raise\nf()\n',
    'rhs_before_attribute_fault': 'def f():\n    global marker\n    try:\n        x=1\n        x.newattr=absent_rhs\n    finally:\n        marker=8\nf()\n',
    'refuse_model_fault': 'marker=0\ndef f():\n    global marker\n    try:\n        marker=4\n        x=1\n        x.newattr=0\n    finally:\n        marker=8\n        return 7\nf()\n',
    'refuse_unchecked_dead_tail': 'def f():\n    try:\n        return 5\n        arbitrary_call()\n    finally:\n        pass\n',
    'refuse_unchecked_nested_finally': 'def f():\n    try:\n        try:\n            return 5\n        finally:\n            pass\n    finally:\n        pass\n',
    'cutoff_in_cleanup': 'marker=0\ndef f():\n    global marker\n    try:\n        marker=4\n        return marker\n    finally:\n        marker=8\n        marker=9\nassert f() == 4\ntail=1\n',
}
LEAN = PEER['LEAN'].replace('["global_x", "marker", "x", "tail", "f", "inc", "dec", "g", "h"]', json.dumps(NAMES)).replace(
    'profile == "cutoff" then 2 else 512', 'profile == "cutoff" then 4 else 512').replace(
    'private def outcome', '''private def inCleanup (invocation : Core.Module.Functions.Invocation) : Json :=
  match invocation.state with
  | .running heap _ (.tryFinally (.inCleanup pending actions) _) _ =>
    Json.mkObj [("pending", toJson (reprStr pending)), ("remaining", toJson actions.length),
      ("marker", bindingView (heap.lookupGlobal invocation.globals "marker"))]
  | _ => Json.null

private def outcome''').replace(
    '  | _ => Json.null\n\nprivate def observe', '''  | .calling invocation _ | .callingAssertion invocation _ _ => inCleanup invocation
  | _ => Json.null

private def observe''').replace(
    '("prefix_parity",', '("live_cleanup", toJson ((List.range 24).map runPrefixView |>.filter (· != Json.null) |>.takeWhile (fun row => (row.getObjVal? "pending").isOk))),\n        ("prefix_parity",')


def stock(tag, code, source):
    space = {'__builtins__': {}}
    error, entered, returned, checkpoint = None, [], [], []
    cut = source.splitlines().index('        marker=9') + 1 if tag == 'cutoff_in_cleanup' else None

    def trace(frame, event, detail):
        if frame.f_code.co_filename == tag and frame.f_code.co_name != '<module>':
            if event == 'call':
                entered.append(frame.f_code.co_name)
            if event == 'return' and type(detail) is int:
                returned.append([frame.f_code.co_name, detail])
            if event == 'line' and frame.f_lineno == cut:
                checkpoint.append(space.get('marker'))
        return trace

    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        exec(code, space)
    except Exception as exc:
        error = [type(exc).__name__, *exc.args]
    finally:
        sys.settrace(previous)
    return dict(error=error, entries=entered, returns=returned, checkpoint=checkpoint,
                globals={n: space.get(n) if type(space.get(n)) is int else None for n in NAMES})


def observe(upstream):
    hashes, cases, reference, lean, snippets = {}, dict(CONTROLS), {}, {}, []
    for name, digest in PINS.items():
        raw = (upstream / PREFIX / name).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest, name
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines) + 1):
            prefix = b''.join(lines[:n])
            tag = f'{name}:{n}'
            hashes[tag] = hashlib.sha256(prefix).hexdigest()
            try:
                compile(prefix, tag, 'exec', dont_inherit=True, optimize=0)
            except SyntaxError:
                continue
            cases[tag] = prefix.decode()
    for i, (tag, source) in enumerate(cases.items()):
        reference[tag] = stock(tag, compile(source, tag, 'exec', dont_inherit=True, optimize=0), source)
        _, marker, module = PEER['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        profile = 'cutoff' if tag == 'cutoff_in_cleanup' else 'empty'
        snippets.append(f'section\nopen Source\nprivate def p{i}' + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "{profile}" p{i}\nend\n')
    replay = PEER['REPLAY']
    for i in range(0, len(snippets), 16):
        lean.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + LEAN, snippets[i:i+16]))
    return dict(revision=subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=reference, lean=lean)


def check(report):
    for tag, row in report['lean'].items():
        if tag.startswith('refuse_unchecked'):
            assert 'bodyShape' in row['compiler'], tag
            continue
        cp = report['cpython'][tag]
        reached = row['ordinary']
        assert reached == row['finite'] and row['prefix_parity'], tag
        assert len(reached['enters']) == len(cp['entries']), tag
        assert reached['heap'] == row['heap'], tag
        assert not row['heap']['writes'], tag
        if tag == 'refuse_model_fault':
            assert cp['error'] is None and cp['globals']['marker'] == 8, tag
            assert 'unsupportedStockAttributeStore' in reached['completion'] and 'directCallFault' in row['seeded'], tag
            assert row['globals']['marker'] == reached['globals']['marker'] == 4 and not row['receipts'], tag
            continue
        assert reached['globals'] == cp['globals'], tag
        if tag == 'cutoff_in_cleanup':
            assert row['globals'] == dict(x=None, marker=8, tail=None) and cp['checkpoint'] == [8], tag
            assert 'directCallFuelExhausted' in row['seeded'] and not row['receipts'], tag
            assert any(p['marker'] == 8 and p['remaining'] == 1 and '.Value.int 4' in p['pending']
                       for p in row['live_cleanup']), tag
            continue
        assert row['globals'] == cp['globals'], tag
        assert all(r[2] is None for r in row['receipts']), tag
        error = cp['error']
        if error is None:
            assert reached['completion'].endswith('.normal') and row['seeded'] == 'Except.ok ()', tag
            observed = [[name, int(value.split('.Value.int ')[1][:-1])] for name, value, _ in row['receipts']]
            expected = [item for item in cp['returns'] if item[0] != 'g']
            assert observed == expected, (tag, observed, expected)
        else:
            if error[0] == 'NameError':
                witness = f'nameError "{error[1].split(chr(39))[1]}"'
            else:
                witness = {'AssertionError': 'assertionError', 'UnboundLocalError': 'unboundLocal 0',
                           'RuntimeError': 'noActiveException'}[error[0]]
            assert witness in reached['completion'] and witness in row['seeded'], tag
            assert len(row['receipts']) == 1 and witness in row['receipts'][0][1], tag
        assert row['heap']['cells'][0] == 37, tag
        if tag == 'same_captured_slot':
            assert row['heap']['cells'][1] == 8 and len(row['heap']['cells']) == 3, tag
        else:
            assert row['heap']['cells'] == [37], tag


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    report = observe(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    check(report)
    print(f"Passed {len(report['cpython'])} CPython 3.13.5 observations and a saved-return cleanup checkpoint")


if __name__ == '__main__':
    main()
