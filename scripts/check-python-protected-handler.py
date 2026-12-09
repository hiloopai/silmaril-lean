#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""CPython 3.13.5 differential for single typed handlers on the module cursor."""

import argparse
import ast
import builtins
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-bounded-tuple-for.py'))
PINS = {
    'testloopfinally1.py': 'c12206e9c44646eb264f9265ed25fa035a90c78ced9b790a22da3c293640ef92',
    'testloopfinally5.py': 'd3b5b0ca4b79c673989c468adc02fb00f03915b968439708e3e9b2d5f169c9c1',
    'testtry12.py': '648bd83c9cc57a17f503fbbc369c75123bcd32c628b45c777d500e562d825889',
}
CLASSES = {'Exception': 'exception', 'RuntimeError': 'runtimeError', 'SyntaxError': 'syntaxError',
           'NameError': 'nameError', 'TypeError': 'typeError', 'AssertionError': 'assertionError'}
CONTROLS = {
    'normal_ignores_unbound_filter': 'try:\n    for x in (1,):\n        y=x\nexcept missing_filter:\n    assert False\nelse:\n    marker=y\nfinally:\n    z=marker\n',
    'skips_else_after_handler': 'try:\n    for x in (1,):\n        raise\nexcept RuntimeError:\n    marker=x\nelse:\n    assert False\nfinally:\n    z=marker\n',
    'filter_reads_reached_value': 'try:\n    for x in (1,):\n        RuntimeError=x\n        raise\nexcept RuntimeError:\n    assert False\nfinally:\n    marker=x\n',
    'missing_filter_replaces_raised': 'try:\n    for x in (1,):\n        raise\nexcept missing_filter:\n    assert False\nfinally:\n    marker=x\n',
    'wrong_filter_keeps_pending_raise': 'try:\n    for x in (1,):\n        raise\nexcept NameError:\n    assert False\nfinally:\n    marker=x\n',
    'ancestor_matches_assertion': 'try:\n    for x in (1,):\n        assert False\nexcept Exception:\n    marker=x\nfinally:\n    z=marker\n',
    'else_error_not_caught_here': 'try:\n    for x in (1,):\n        y=x\nexcept NameError:\n    assert False\nelse:\n    y=missing_else\nfinally:\n    marker=x\n',
    'handler_error_not_caught_here': 'try:\n    for x in (1,):\n        y=missing_body\nexcept NameError:\n    y=missing_handler\nfinally:\n    marker=x\n',
    'cleanup_runs_with_replacement_active': 'try:\n    try:\n        for x in (1,):\n            raise\n    except missing_filter:\n        assert False\n    finally:\n        marker=x\n        raise\nexcept NameError:\n    z=marker\n',
    'handled_error_is_not_active_in_finally': 'try:\n    for x in (1,):\n        y=missing_body\nexcept NameError:\n    marker=x\nfinally:\n    raise\n',
    'outer_caught_error_active_in_inner_else': 'try:\n    for x in (1,):\n        y=missing_body\nexcept NameError:\n    try:\n        marker=x\n    except missing_filter:\n        assert False\n    else:\n        raise\nfinally:\n    z=marker\n',
    'break_bypasses_both_handlers_and_else': 'for x in (1,2):\n    try:\n        break\n    except missing_filter:\n        assert False\n    else:\n        assert False\n    finally:\n        marker=x\nelse:\n    assert False\n',
    'cleanup_break_replaces_handler_error': 'for x in (1,2):\n    try:\n        y=missing_body\n    except NameError:\n        marker=x\n        y=missing_handler\n    finally:\n        break\nelse:\n    assert False\n',
    'model_refusal_skips_handler_and_finally': 'marker=0\ntry:\n    for x in (1,):\n        assert None <= x\nexcept Exception:\n    marker=1\nfinally:\n    z=x\n',
    'cutoff_after_handler_store': 'marker=0\ntry:\n    for x in (1,):\n        raise\nexcept RuntimeError:\n    marker=x\n    y=9\nfinally:\n    z=10\n',
    'refuse_filter_tuple': 'for x in (1,):\n    try:\n        raise\n    except (NameError, RuntimeError):\n        y=x\n',
    'refuse_handler_target': 'for x in (1,):\n    try:\n        raise\n    except RuntimeError as e:\n        y=x\n',
    'refuse_two_handlers': 'for x in (1,):\n    try:\n        raise\n    except NameError:\n        y=x\n    except RuntimeError:\n        z=x\n',
}


def observer():
    lean = PEER['LEAN']
    start = lean.index('  let kinds : Bindings')
    end = lean.index('\nprivate def bindingView', start)
    kinds = ', '.join(f'("{n}", .exceptionClass .{kind})' for n, kind in CLASSES.items())
    lean = lean[:start] + f'''  let kinds : Bindings := [{kinds}]
  if profile == "empty" then .empty
  else if profile == "preamble" then ⟨kinds, []⟩ else ⟨[], kinds⟩
''' + lean[end:]
    return lean.replace('"ordinary_at_3", runPrefixView 3', '"ordinary_at_6", runPrefixView 6').replace(
        'profile == "cutoff" then 2 else 512', 'profile == "cutoff" then 5 else 512')


def stock(tag, profile, source):
    classes = {n: getattr(builtins, n) for n in CLASSES}
    space = {'__builtins__': {} if profile in ('empty', 'preamble') else classes}
    if profile == 'preamble':
        space.update(classes)
    checkpoint = []
    checkpoint_line = source.splitlines().index('    y=9') + 1 if profile == 'cutoff' else None

    def bindings():
        return {n: space.get(n) for n in PEER['NAMES']}

    def trace(frame, event, arg):
        if frame.f_code.co_filename == tag and event == 'line' and frame.f_lineno == checkpoint_line:
            checkpoint.append(bindings())
        return trace

    previous, error = sys.gettrace(), None
    try:
        if profile == 'cutoff':
            sys.settrace(trace)
        exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), space)
    except Exception as exc:
        error = [type(exc).__name__, *exc.args]
    finally:
        sys.settrace(previous)
    return {'error': error, 'globals': bindings(), 'checkpoint': checkpoint}


def gather(upstream):
    hashes, cases, observed, lean = {}, dict(CONTROLS), {}, {}
    for name, digest in PINS.items():
        raw = (upstream / PEER['PREFIX'] / name).read_bytes()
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
    snippets = []
    for tag, source in cases.items():
        _, marker, code = PEER['PEER']['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        profiles = ('cutoff',) if tag.startswith('cutoff_') else ('empty', 'builtin', 'preamble')
        for profile in profiles:
            key = f'{tag}:{profile}'
            observed[key] = stock(tag, profile, source)
            index = len(snippets)
            snippets.append(f'section\nopen Source\nprivate def p{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                            + f'\n#eval observe "{key}" "{profile}" p{index}\nend\n')
    replay = PEER['PEER']['REPLAY']
    for i in range(0, len(snippets), 16):
        lean.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + observer(), snippets[i:i+16]))
    return dict(revision=subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=observed, lean=lean)


def check(report):
    for key, row in report['lean'].items():
        if key.startswith('refuse_'):
            assert 'statementProfile' in row.get('compiler', ''), key
            continue
        reached = row['ordinary']
        assert reached == row['finite'] and row['prefix_parity'], key
        assert not reached['enters'] and not row['receipts'], key
        assert reached['heap'] == row['heap'] == {'cells': [37], 'writes': []}, key
        expected = report['cpython'][key]
        error = expected['error']
        if key.startswith('cutoff_'):
            assert error is None and reached['globals'] == expected['globals'], key
            assert reached['completion'].endswith('.normal') and 'tupleForFuelExhausted' in row['seeded'], key
            assert expected['checkpoint'] == [dict(x=1, y=None, z=None, marker=1, tail=None)], key
            assert [row['globals']] == expected['checkpoint'], key
            assert row['ordinary_at_6'] == dict(live=True, heap=row['heap'], globals=row['globals']), key
        elif key.startswith('model_refusal_'):
            # CPython raises TypeError and runs cleanup; an explicit Exception class catches it.
            if key.endswith(':empty'):
                assert error == ['NameError', "name 'Exception' is not defined"] and expected['globals']['marker'] == 0, key
            else:
                assert error is None and expected['globals']['marker'] == 1, key
            assert expected['globals']['z'] == 1, key
            assert reached['completion'].endswith('.scalarProfile') and '.ModuleFailure.unsupported' in row['seeded'], key
            assert row['globals'] == reached['globals'] == dict(x=1, y=None, z=None, marker=0, tail=None), key
        else:
            assert row['globals'] == reached['globals'] == expected['globals'], key
            if error is None:
                assert reached['completion'].endswith('.normal') and row['seeded'] == 'Except.ok ()', key
                continue
            if error[0] == 'NameError':
                witness = f'nameError "{error[1].split(chr(39))[1]}"'
            elif error[0] == 'RuntimeError':
                assert error[1] == 'No active exception to reraise', key
                witness = 'noActiveException'
            elif error[0] == 'TypeError':
                assert error[1] == 'catching classes that do not inherit from BaseException is not allowed', key
                witness = 'invalidHandlerClass'
            else:
                assert error[0] in CLASSES, key
                witness = f'ExceptionClass.{CLASSES[error[0]]}'
            assert witness in reached['completion'] and witness in row['seeded'], key
    for name, n in [('testloopfinally1.py', 14), ('testloopfinally5.py', 13), ('testtry12.py', 11)]:
        rows = report['lean']
        assert rows[f'{name}:{n}:builtin']['seeded'] == rows[f'{name}:{n}:preamble']['seeded'] == 'Except.ok ()'
        assert 'nameError' in rows[f'{name}:{n}:empty']['seeded']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    report = gather(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    check(report)
    print(f"Passed {len(report['cpython'])} CPython 3.13.5 observations and an active-handler cutoff checkpoint")


if __name__ == '__main__':
    main()
