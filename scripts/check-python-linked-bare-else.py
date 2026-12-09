#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Match the unchanged elseReturn pin and linked recovery controls to CPython."""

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
PIN = 'tests/python/programs/original/lambda-py/python-reference/exceptions/elseReturn.py'
DIGEST = '04bd60ee6c7ac38bdf3a542b108384dc42bc068a254f6f8ea8df97f8b11a7062'
NAMES = ('x', 'marker', 'tail')
CONTROLS = {
    'return_skips_handler_and_else': '''def f():
    global marker
    try:
        marker = 4
        return marker
    except:
        marker = 8
    else:
        marker = 9
        return 0
assert f() == 4
''',
    'handled_then_tail': '''def f():
    global marker
    try:
        marker = 4
        unused = absent_body
    except:
        marker = 8
    else:
        marker = 9
        return 0
    return marker
assert f() == 8
''',
    'handler_return': '''def f():
    try:
        assert False
    except:
        return 8
    else:
        return 9
assert f() == 8
''',
    'active_reraise': '''def f():
    global marker
    try:
        marker = 4
        unused = absent_body
    except:
        marker = 8
        raise
    else:
        return 9
f()
tail = 1
''',
    'handler_replacement': '''def f():
    global marker
    try:
        assert False
    except:
        marker = 8
        return absent_arm
    else:
        return 9
f()
tail = 1
''',
    'else_error_not_caught': '''def f():
    global marker
    try:
        marker = 4
    except:
        marker = 8
    else:
        marker = 9
        return absent_else
f()
tail = 1
''',
    'clear_active_after_arm': '''def f():
    global marker
    try:
        unused = absent_body
    except:
        marker = 8
    else:
        return 6
    try:
        raise
    finally:
        marker = 9
f()
tail = 1
''',
    'capture_slot_in_else': '''x = 3
def f():
    x = 5
    def g():
        nonlocal x
        try:
            assert x == 5
        except:
            x = 6
        else:
            x = 8
            return x
        return 9
    assert g() == 8
    return x
assert f() == 8
assert x == 3
''',
    'model_fault_bypasses_arm': '''def f():
    global marker
    try:
        marker = 4
        obj = 1
        obj.attr = 0
    except:
        marker = 8
        return 7
    else:
        return 9
assert f() == 7
''',
    'cutoff_else': '''marker = 0
def f():
    global marker
    try:
        pass
    except:
        marker = 4
    else:
        marker = 8
        marker = 9
        return marker
assert f() == 9
tail = 1
''',
    'cutoff_arm': '''marker = 0
def f():
    global marker
    try:
        unused = absent_body
    except:
        marker = 8
        marker = 9
        return marker
    else:
        return 4
assert f() == 9
tail = 1
''',
    'refuse_typed_else': 'def f():\n    try:\n        pass\n    except TypeError:\n        pass\n    else:\n        return 4\n',
    'refuse_nested_body': 'def f():\n    try:\n        try:\n            pass\n        finally:\n            pass\n    except:\n        pass\n    else:\n        return 4\n',
}
LEAN = PEER['LEAN'].replace(json.dumps(PEER['NAMES']), json.dumps(NAMES)).replace(
    'profile == "cutoff" then 2 else 512', 'profile == "cutoff" then 3 else 512').replace(
    'private def outcome', '''private def recoveryCheckpoint (invocation : Core.Module.Functions.Invocation) : Json :=
  match invocation.state with
  | .running heap _ (.tryFinally cursor _) _ =>
    let marker := bindingView (heap.lookupGlobal invocation.globals "marker")
    match cursor with
    | .inElse tail => Json.arr #[toJson "else", Json.null, marker, toJson tail.length]
    | .inHandler active tail => Json.arr #[toJson "arm", toJson (reprStr active), marker, toJson tail.length]
    | _ => Json.null
  | _ => Json.null

private def outcome''').replace(
    '  | _ => Json.null\n\nprivate def observe', '''  | .calling invocation _ | .callingAssertion invocation _ _ => recoveryCheckpoint invocation
  | _ => Json.null

private def observe''').replace(
    '("prefix_parity",', '''("checkpoints", toJson ((List.range 32).map runPrefixView |>.filter (fun row => row.getArr?.isOk))),
        ("prefix_parity",''')


def execute(tag, source, code):
    space = {'__builtins__': {}}
    error, entries, returns, checkpoints = None, [], [], []
    cutoff = source.splitlines().index('        marker = 9') + 1 if tag.startswith('cutoff_') else None

    def trace(frame, event, arg):
        if frame.f_code.co_filename == tag and frame.f_code.co_name != '<module>':
            if event == 'call':
                entries.append(frame.f_code.co_name)
            if event == 'return' and type(arg) is int and frame.f_back.f_code.co_name == '<module>':
                returns.append([frame.f_code.co_name, arg])
            if event == 'line' and frame.f_lineno == cutoff:
                active = sys.exception()
                checkpoints.append([space.get('marker'), type(active).__name__ if active else None])
        return trace

    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        exec(code, space)
    except Exception as exc:
        error = [type(exc).__name__, *exc.args]
    finally:
        sys.settrace(previous)
    return dict(error=error, entries=entries, returns=returns, checkpoints=checkpoints,
                globals={name: space.get(name) for name in NAMES})


def observe(upstream):
    raw = (upstream / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    lines, cases, hashes = raw.splitlines(keepends=True), dict(CONTROLS), {}
    for n in range(1, len(lines) + 1):
        prefix = b''.join(lines[:n])
        tag = f'elseReturn.py:{n}'
        hashes[tag] = hashlib.sha256(prefix).hexdigest()
        try:
            compile(prefix, tag, 'exec', dont_inherit=True, optimize=0)
        except SyntaxError:
            continue
        cases[tag] = prefix.decode()
    refs, lean, snippets = {}, {}, []
    for i, (tag, source) in enumerate(cases.items()):
        code = compile(source, tag, 'exec', dont_inherit=True, optimize=0)
        refs[tag] = execute(tag, source, code)
        _, marker, module = PEER['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        profile = 'cutoff' if tag.startswith('cutoff_') else 'empty'
        snippets.append(f'section\nopen Source\nprivate def p{i}' + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "{profile}" p{i}\nend\n')
    replay = PEER['REPLAY']
    for i in range(0, len(snippets), 16):
        lean.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + LEAN, snippets[i:i+16]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=refs, lean=lean)


def check(report):
    assert set(report['cpython']) == set(report['lean'])
    for tag, row in report['lean'].items():
        if tag.startswith('refuse_'):
            assert 'bodyShape' in row['compiler'], tag
            continue
        state, cp = row['ordinary'], report['cpython'][tag]
        assert state == row['finite'] and row['prefix_parity'], tag
        assert len(state['enters']) == len(cp['entries']), tag
        assert state['heap'] == row['heap'] and not row['heap']['writes'], tag
        if tag == 'model_fault_bypasses_arm':
            assert cp['error'] is None and cp['globals']['marker'] == 8, tag
            assert 'unsupportedStockAttributeStore' in state['completion'] and 'directCallFault' in row['seeded'], tag
            assert state['globals']['marker'] == row['globals']['marker'] == 4 and not row['receipts'], tag
            continue
        assert state['globals'] == cp['globals'], tag
        if tag.startswith('cutoff_'):
            branch = tag.removeprefix('cutoff_')
            assert 'directCallFuelExhausted' in row['seeded'] and not row['receipts'], tag
            assert cp['checkpoints'] == [[8, 'NameError' if branch == 'arm' else None]], tag
            assert row['globals'] == dict(x=None, marker=8, tail=None), tag
            assert any(p[0] == branch and p[2:] == [8, 2] and
                       ('nameError "absent_body"' in p[1] if branch == 'arm' else p[1] is None)
                       for p in row['checkpoints']), tag
            continue
        assert row['globals'] == cp['globals'], tag
        assert all(receipt[2] is None for receipt in row['receipts']), tag
        if cp['error'] is None:
            assert state['completion'].endswith('.normal') and row['seeded'] == 'Except.ok ()', tag
            returned = [[name, int(value.split('.Value.int ')[1][:-1])] for name, value, _ in row['receipts']]
            assert returned == cp['returns'], tag
        else:
            witness = ('noActiveException' if cp['error'][0] == 'RuntimeError' else
                       f'nameError "{cp["error"][1].split(chr(39))[1]}"')
            assert all(witness in outcome for outcome in (state['completion'], row['seeded'])), tag
            assert len(row['receipts']) == 1 and witness in row['receipts'][0][1], tag
    assert report['cpython']['elseReturn.py:10']['returns'] == [['f', 4]]
    assert report['lean']['capture_slot_in_else']['heap']['cells'][1] == 8


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    report = observe(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    check(report)
    print(f"Passed {len(report['cpython'])} CPython 3.13.5 observations, {len(report['hashes'])} physical pin hashes and two live cutoffs")


if __name__ == '__main__':
    main()
