#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare exact legacy lambda prefixes and closed tuple-spread controls."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-saved-default-callback.py'))
PINS = {
    'lambda_defaults': 'c2aa209100a8ae099b184ec029e945af540ba89cd30def7acdae1502f2e40849',
    'lambda_stararg': 'db8b70511639ed4d9137cb37adbe5fdf0b4e5db6f4f0950cbb00e52c3cfc0a65',
}
PLACEMENTS = ('empty', 'builtin', 'preamble')


def replay(upstream):
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](upstream)
    cases, hashes = {}, {}
    for pin, digest in PINS.items():
        raw = (upstream / 'tests/python/programs/original/lambda-py/python-reference/functions' / f'{pin}.py').read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest
        lines = raw.splitlines(keepends=True)
        assert len(lines) == 32
        for n in range(1, 33):
            source = b''.join(lines[:n])
            hashes[f'{pin}:{n}'] = hashlib.sha256(source).hexdigest()
            for placement in PLACEMENTS:
                cases[f'{pin}:{n}:{placement}'] = (placement, source.decode())
        cases[f'{pin}:helpers_only'] = ('helpers_only', raw.decode())

    scalar = 'f=lambda a=7:a\n'
    pair = 'f=lambda a,b=2:(a,b)\n'
    mixed = 'f=lambda a,b=2,*c:(a,b,c)\n'
    cases.update({
        'signed_alias': ('preamble', 'check=___assertEqual\n' + scalar + 'check(f(*(-8,)), -8)\n'),
        'live_rebind': ('builtin', 'other=lambda a=8:a\n' + scalar + 'f=other\n___assertEqual(f(*()), 8)\n'),
        'scalar_inequality': ('builtin', scalar + '___assertEqual(f(*()), 8)\ntail=1\n'),
        'outer_first': ('builtin', scalar + 'missing(absent(*()), 7)\ntail=1\n'),
        'inner_first': ('builtin', scalar + '___assertEqual(absent(*()), 7)\ntail=1\n'),
        'shortage': ('builtin', pair + '___assertEqual(f(*()), (1,2))\ntail=1\n'),
        'excess': ('builtin', pair + '___assertEqual(f(1,*(2,3)), (1,2))\ntail=1\n'),
        'ordered_mismatch': ('builtin', mixed + '___assertEqual(f(1,*(2,3,4)), (1,2,(4,3)))\ntail=1\n'),
        'nested_cutoff': ('cutoff', mixed + '___assertEqual(f(1,*(2,3,4)), (1,2,(3,4)))\ntail=1\n'),
        'shadow': ('builtin', '___assertEqual=42\n' + scalar + '___assertEqual(f(*()), 7)\ntail=1\n'),
        'refuse_computed': ('builtin', scalar + '___assertEqual(f(*(3+4,)), 7)\n'),
        'refuse_named': ('builtin', 'values=(7,)\n' + scalar + '___assertEqual(f(*values), 7)\n'),
        'refuse_multiple': ('builtin', scalar + '___assertEqual(f(*(), *(7,)), 7)\n'),
        'refuse_keyword': ('builtin', scalar + '___assertEqual(f(*(), a=7), 7)\n'),
        'refuse_bool': ('builtin', scalar + '___assertEqual(f(*(True,)), 1)\n'),
        'refuse_wider': ('builtin', mixed + '___assertEqual(f(*(1,2,3,4,5)), (1,2,(3,4,5)))\n'),
        'refuse_prefix_read': ('builtin', 'value=7\n' + scalar + '___assertEqual(f(value,*()), 7)\n'),
    })
    stock, lean, snippets = {}, {}, []
    for index, (tag, (placement, source)) in enumerate(cases.items()):
        stock[tag] = PEER['cpython'](tag, placement, source, helpers)
        _, marker, code = PEER['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def star{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarize "{tag}" "{placement}" star{index}\nend\n')
    replay = PEER['REPLAY']
    for i in range(0, len(snippets), 32):
        lean.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + PEER['LEAN'], snippets[i:i+32]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=stock, lean=lean)


def check(report):
    stock, model = report['cpython'], report['lean']
    for tag, row in model.items():
        if tag.startswith('refuse_'):
            assert 'expressionProfile' in row['compiler'] and stock[tag]['error'] is None, tag
        else:
            assert 'compiler' not in row and row['ordinary'] == row['finite'] and row['prefix_parity'], tag
    for pin in PINS:
        for n in range(1, 33):
            for placement in PLACEMENTS:
                tag = f'{pin}:{n}:{placement}'
                row = model[tag]
                if placement == 'empty' and n >= 4:
                    assert stock[tag]['error'] == ['NameError', "name '___assertEqual' is not defined"], tag
                    assert 'nameError "___assertEqual"' in row['seeded'] and not row['receipts'], tag
                    assert 'nameError "___assertEqual"' in row['ordinary']['detail']['completion'], tag
                else:
                    assert stock[tag]['error'] is None and row['seeded'] == 'Except.ok ()', tag
                    assert row['ordinary']['detail']['completion'].endswith('.Completion.normal'), tag
                    assert row['seeded_heap'] == row['ordinary']['detail']['heap'], tag
                    entered = [event for event in row['ordinary']['events'] if event[0] == 'enter']
                    assert len(entered) == len(stock[tag]['entered']), tag
    for placement in PLACEMENTS:
        left, right = (f'{pin}:32:{placement}' for pin in PINS)
        assert stock[left] == stock[right]
        assert model[left] == model[right]
    for pin in PINS:
        tag = f'{pin}:helpers_only'
        row = model[tag]
        assert stock[tag]['error'] == ['NameError', "name 'TypeError' is not defined"]
        assert 'nameError "TypeError"' in row['seeded'] and 'nameError "TypeError"' in row['ordinary']['detail']['completion']
        assert row['receipts'] == model[f'{pin}:12:builtin']['receipts']
        assert row['seeded_heap'] == model[f'{pin}:12:builtin']['seeded_heap']
    full = model['lambda_stararg:32:builtin']
    cells = full['seeded_heap']['cells']
    assert cells[-6:] == [[11, 2, dict(address=None, items=[])], [11, 22, dict(address=None, items=[])],
                          [33], [11, 22, dict(address=len(cells)-4, items=[33])],
                          [33, 44], [11, 22, dict(address=len(cells)-2, items=[33, 44])]]
    assert full['receipts'][-1][2].endswith('.RuntimeError.positionalArity 1 0)')
    assert model['signed_alias']['seeded'] == 'Except.ok ()'
    assert [r[0] for r in model['signed_alias']['receipts']] == ['f', 'check']
    rebound = model['live_rebind']
    assert stock['live_rebind']['entered'] == [[8]] and rebound['seeded'] == 'Except.ok ()'
    assert rebound['receipts'][0][0] == 'f' and rebound['receipts'][0][1].endswith('.Value.int 8)')
    for tag, reason in [('outer_first', 'nameError "missing"'), ('inner_first', 'nameError "absent"'),
                        ('shortage', 'positionalArity 1 0'), ('excess', 'positionalArity 2 3')]:
        row = model[tag]
        assert reason in row['seeded'] and reason in row['ordinary']['detail']['completion'], tag
        assert not stock[tag]['entered'] and not row['tail'] and row['seeded_heap']['cells'] == [37], tag
        assert not any(r[0] == '___assertEqual' for r in row['receipts']), tag
    for tag in ('scalar_inequality', 'ordered_mismatch'):
        row = model[tag]
        assert stock[tag]['error'][0] == 'AssertionError' and not row['tail'], tag
        assert row['ordinary']['detail']['heap'] == row['seeded_heap']
        assert [r[0] for r in row['receipts']] == ['f', '___assertEqual'], tag
    assert 'unequalIntegers 7 8' in model['scalar_inequality']['ordinary']['detail']['completion']
    mismatch = model['ordered_mismatch']['receipts'][-1][1]
    assert 'intTuple (some 1) [3, 4]' in mismatch and 'intTuple none [4, 3]' in mismatch
    cutoff = model['nested_cutoff']
    assert stock['nested_cutoff']['error'] is None and 'directCallFuelExhausted' in cutoff['seeded']
    assert cutoff['seeded_heap']['cells'] == [37, [3, 4], [1, 2, dict(address=1, items=[3, 4])]]
    assert not cutoff['receipts'] and not cutoff['tail']
    assert any(step['detail']['heap'] == cutoff['seeded_heap'] for step in cutoff['nested_prefixes'])
    assert stock['shadow']['error'][0] == 'TypeError' and model['shadow']['seeded'] != 'Except.ok ()'
    assert 'notCallable' in model['shadow']['ordinary']['detail']['completion']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    report = replay(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    check(report)
    print(f"Passed {len(report['lean'])} CPython 3.13.5 source observations (192 exact pin/placement pairs)")


if __name__ == '__main__':
    main()
