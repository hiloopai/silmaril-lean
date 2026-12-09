#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay unchanged keyword-call prefixes with the two fixed helper placements."""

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
BASE = 'tests/python/programs/original/lambda-py/python-reference/functions/'
PINS = {
    'keywords_args1.py': '71494b31c6a1ba5b7f538a95569e12db9a7a525e6536734d02407d100d247e36',
    'keywords_args2.py': '51f7978adb4e40d769e014574702a3a7c3075935c30273c70c9b010e0461e73f',
    'keywords_args3.py': '7bc289df56f2fe5602b09c60b2a21de2fc07eb2e3a6b9e230aab6bdb9d679d13',
}
DEFINE = 'marker = 4\ndef f(a, b=2, c=3):\n    return (a, b, c)\n'
CONTROLS = {
    'reordered': ('builtin', DEFINE + '___assertEqual(f(c=-9, a=5), (5, 2, -9))\ntail = 1\n'),
    'cutoff': ('builtin', DEFINE + '___assertEqual(f(c=-9, a=5), (5, 2, -9))\ntail = 1\n'),
    'unequal': ('builtin', DEFINE + '___assertEqual(f(c=9, a=5), (5, 2, 0))\ntail = 1\n'),
    'duplicate': ('builtin', DEFINE + '___assertEqual(f(1, a=2), (1, 2, 3))\ntail = 1\n'),
    'duplicate_spreads': ('builtin', DEFINE + '___assertEqual(f(**{"a": 2}, **{"a": 1}), (1, 2, 3))\n'),
    'unknown': ('builtin', DEFINE + '___assertEqual(f(1, z=2), (1, 2, 3))\ntail = 1\n'),
    'missing': ('builtin', DEFINE + '___assertEqual(f(c=9), (1, 2, 9))\ntail = 1\n'),
    'posonly': ('builtin', DEFINE.replace('a, b=', 'a, /, b=') + '___assertEqual(f(a=1), (1, 2, 3))\n'),
    'refuse_live': ('builtin', DEFINE + '___assertEqual(f(a=marker), (4, 2, 3))\n'),
    'refuse_display_duplicate': ('builtin', DEFINE + '___assertEqual(f(**{"a": 2, "a": 1}), (1, 2, 3))\n'),
    'unselected': ('builtin', DEFINE + 'marker = 5\n___assertEqual(f(a=1), (1, 2, 3))\ntail = 1\n'),
    'masked_outer': ('builtin', '___assertEqual = 0\n' + DEFINE + '___assertEqual(f(a=1), (1, 2, 3))\n'),
    'missing_outer': ('empty', DEFINE + '___assertEqual(absent(a=1), (1, 2, 3))\ntail = 1\n'),
    'missing_inner': ('builtin', DEFINE + '___assertEqual(absent(a=1), (1, 2, 3))\ntail = 1\n'),
}
LEAN = PEER['LEAN'].replace('kinds ++ helpers', 'helpers').replace('⟨helpers, kinds⟩', '⟨helpers, []⟩').replace(
    '  let kinds : Bindings := [("UnboundLocalError", .exceptionClass .unboundLocalError),\n'
    '    ("NameError", .exceptionClass .nameError)]\n', '').replace(
        'if profile == "cutoff" then 2 else 512', 'if tag == "cutoff" then 2 else 512').replace(
        '  | _ => Json.null\n\nprivate def observe', '''  | .selectedTupleCall progress .. =>
    let heap := match progress.active.project with
      | .running heap .. | .delivering heap .. | .receiving heap .. | .finished heap .. | .faulted heap .. => heap
    Json.mkObj [("live", toJson true), ("heap", viewHeap heap), ("enters", toJson enters)]
  | _ => Json.null

private def observe''').replace(
        '("seeded", toJson (reprStr run.completion))',
        '("cutoff_prefix", runPrefixView 5), ("seeded", toJson (reprStr run.completion))')


def stock(tag, profile, source, helpers):
    env = {'__builtins__': helpers if profile == 'builtin' else {}}
    if profile == 'preamble':
        env.update(helpers)
    returned = []

    def trace(frame, event, arg):
        if frame.f_code.co_filename == tag and frame.f_code.co_name == 'f' and event == 'return':
            returned.append(list(arg))
        return trace

    prior = sys.gettrace()
    error = None
    try:
        sys.settrace(trace)
        exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), env)
    except Exception as exc:
        error = [type(exc).__name__, *exc.args]
    finally:
        sys.settrace(prior)
    return dict(error=error, returned=returned, marker=env.get('marker'), tail=env.get('tail'))


def observe(upstream):
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](upstream)
    helpers = {name: helpers[name] for name in ('___assertEqual', '___assertRaises')}
    cases, hashes = dict(CONTROLS), {}
    for pin, digest in PINS.items():
        raw = (upstream / BASE / pin).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest, pin
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines)+1):
            source = b''.join(lines[:n]).decode()
            tag = f'{pin}:{n}'
            hashes[tag] = hashlib.sha256(source.encode()).hexdigest()
            try:
                compile(source, tag, 'exec', dont_inherit=True, optimize=0)
            except SyntaxError:
                continue
            for profile in ('empty', 'builtin', 'preamble'):
                cases[f'{tag}:{profile}'] = (profile, source)
    cpython, lean, snippets = {}, {}, []
    for i, (tag, (profile, source)) in enumerate(cases.items()):
        cpython[tag] = stock(tag, profile, source, helpers)
        _, marker, body = PEER['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "{profile}" p{i}\nend')
    replay = PEER['REPLAY']
    for i in range(0, len(snippets), 24):
        lean.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + LEAN, snippets[i:i+24]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=cpython, lean=lean)


def check(report):
    for tag, cp in report['cpython'].items():
        row = report['lean'][tag]
        if tag.startswith('refuse_'):
            assert 'expressionProfile' in row['compiler'], tag
            continue
        reached = row['ordinary']
        assert row['finite'] == reached and row['prefix_parity'], tag
        if tag == 'cutoff':
            assert row['seeded'].endswith('.directCallFuelExhausted)') and not row['receipts'], tag
            assert row['globals']['marker'] == 4 and row['globals']['tail'] is None, tag
            prefix = row['cutoff_prefix']
            assert prefix['live'] and len(prefix['enters']) == 1, tag
            assert row['heap'] == prefix['heap'] == {'cells': [37, *cp['returned']], 'writes': []}, tag
            continue
        assert row['heap'] == reached['heap'] and not row['heap']['writes'], tag
        for name in ('marker', 'tail'):
            # Profile refusals do not continue even if CPython can run them.
            want = None if tag == 'unselected' and name == 'tail' else cp[name]
            assert row['globals'][name] == reached['globals'][name] == want, tag
        if tag in ('duplicate', 'duplicate_spreads', 'unknown', 'missing', 'posonly', 'unselected', 'masked_outer'):
            assert 'scalarProfile' in reached['completion'] and row['seeded'].endswith('.unsupported)'), tag
            if tag == 'masked_outer':
                assert cp['error'][0] == 'TypeError' and cp['returned'] == [[1, 2, 3]], tag
            elif tag != 'unselected':
                assert cp['error'][0] == 'TypeError' and not cp['returned'], tag
            assert not reached['enters'] and not row['receipts'] and row['heap']['cells'] == [37], tag
            continue
        assert len(reached['enters']) == len(cp['returned']), tag
        assert row['heap']['cells'] == [37, *cp['returned']], tag
        assert [r[0] for r in row['receipts']] == ['f', '___assertEqual'] * len(cp['returned']), tag
        assert all('Except.ok' in r[1] and r[2] is None for r in row['receipts'][::2]), tag
        if cp['error'] is None:
            assert reached['completion'].endswith('.normal') and row['seeded'] == 'Except.ok ()', tag
            assert all('Except.ok' in r[1] for r in row['receipts']), tag
        elif cp['error'][0] == 'NameError':
            absent = 'absent' if tag == 'missing_inner' else '___assertEqual'
            assert all(f'nameError "{absent}"' in o for o in (reached['completion'], row['seeded'])), tag
        else:
            assert tag == 'unequal' and cp['error'][0] == 'AssertionError', tag
            assert 'assertionTuplePair' in reached['completion'] and 'assertionTuplePair' in row['seeded'], tag
            assert 'assertionError' in row['receipts'][-1][1], tag


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5), sys.version
    report = observe(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    if not args.baseline:
        check(report)
    print(f'{len(report["lean"])} observations; {len(report["hashes"])} physical-prefix hashes')


if __name__ == '__main__':
    main()
