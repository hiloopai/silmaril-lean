#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Checked named-definition counterparts of the pinned saved-default lambdas."""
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
    'func_defaults': '99d4c9d546ea7a6c1368a44836d1318f96b8a319c419b264f7b02d59a1277a6a',
    'func_stararg': 'f5f637bc62bda73e32de1024d34d4cff4202855cb86c8470f1bc3b1c9636184a',
}


def stock(tag, profile, source, helpers):
    classes = {'TypeError': TypeError}
    env = {'__builtins__': {} if profile == 'helpers_only' else classes}
    if profile != 'empty':
        (env if profile == 'preamble' else env['__builtins__']).update(helpers)
    arrived, children, caught = [], [], []
    helper_code = helpers['___assertRaises'].__code__

    def trace(frame, event, value):
        if frame.f_code is helper_code and event == 'exception':
            caught.append(type(value[1]).__name__)
        elif frame.f_code.co_filename == tag and frame.f_code.co_name != '<module>':
            if event == 'call':
                arrived.append([frame.f_code.co_name, list(frame.f_locals.values())])
            elif event == 'return' and isinstance(value, tuple) and isinstance(frame.f_locals.get('c'), tuple):
                children.append([value, value[-1] is frame.f_locals['c']])
        return trace

    old = sys.gettrace()
    error = None
    try:
        sys.settrace(trace)
        exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), env)
    except Exception as exc:
        error = [type(exc).__name__, *exc.args]
    finally:
        sys.settrace(old)
    return dict(error=error, arrived=arrived, children=children, caught=caught, tail='tail' in env, marker=env.get('marker'))


def observe(upstream):
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](upstream)
    cases, hashes = {}, {}
    for pin, digest in PINS.items():
        raw = (upstream / 'tests/python/programs/original/lambda-py/python-reference/functions' / f'{pin}.py').read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest
        lines = raw.splitlines(keepends=True)
        assert len(lines) == 36
        for n in range(1, 37):
            prefix = b''.join(lines[:n])
            hashes[f'{pin}:{n}'] = hashlib.sha256(prefix).hexdigest()
            if n in (2, 9, 19, 29):  # incomplete def headers
                continue
            for profile in ('empty', 'builtin', 'preamble'):
                cases[f'{pin}:{n}:{profile}'] = (profile, prefix.decode())
        cases[f'{pin}:helpers_only'] = ('helpers_only', raw.decode())

    mixed = 'def f(a,b=2,*c):\n    return (a,b,c)\n'
    cases.update({
        'named_alias': ('preamble', 'check=___assertEqual\n' + mixed + 'check(f(11,22,33),(11,22,(33,)))\n'),
        'named_unequal': ('builtin', mixed + '___assertEqual(f(1,2,3,4),(1,2,(4,3)))\ntail=1\n'),
        'nested_cutoff': ('cutoff', mixed + '___assertEqual(f(1,2,3,4),(1,2,(3,4)))\ntail=1\n'),
        'named_shortage': ('builtin', mixed + '___assertEqual(f(),(1,2,()))\ntail=1\n'),
        'other_fixed_body': ('builtin', 'marker=0\ndef f(a,b=2):\n    global marker\n    marker=a\n'
                             '    return (a,b)\nf(11)\ntail=1\n'),
        'refuse_statements': ('builtin', 'marker=0\ndef f(a,b=2,*c):\n    global marker\n    marker=a\n'
                              '    return (a,b,c)\nf(11)\n'),
        'refuse_computed': ('builtin', mixed.replace('b=2', 'b=1+1') + 'f(11)\n'),
        'refuse_nonlocal': ('builtin', 'marker=0\n' + mixed.replace('(a,b,c)', '(marker,b,c)') + 'f(11)\n'),
        'refuse_keyword': ('builtin', mixed.replace('*c', '*c,d=3') + 'f(11)\n'),
    })
    cpython, lean, snippets = {}, {}, []
    for index, (tag, (profile, source)) in enumerate(cases.items()):
        cpython[tag] = stock(tag, profile, source, helpers)
        _, marker, code = PEER['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def probe{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarize "{tag}" "{profile}" probe{index}\nend\n')
    replay = PEER['REPLAY']
    for i in range(0, len(snippets), 32):
        lean.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + PEER['LEAN'], snippets[i:i+32]))
    return dict(revision=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
                hashes=hashes, cpython=cpython, lean=lean)


def check(report):
    cpython, model = report['cpython'], report['lean']
    for tag, row in model.items():
        if tag.startswith('refuse_'):
            assert 'parameterProfile' in row['compiler'] and cpython[tag]['error'] is None, tag
            continue
        assert row['ordinary'] == row['finite'] and row['prefix_parity'], tag
        if tag.startswith('func_'):
            words = tag.split(':')
            if tag.endswith(':helpers_only'):
                error = 'TypeError'
            elif tag.endswith(':empty') and int(words[1]) >= 5:
                error = '___assertEqual'
            else:
                error = None
            if error:
                assert cpython[tag]['error'] == ['NameError', f"name '{error}' is not defined"], tag
                assert f'nameError "{error}"' in row['ordinary']['detail']['completion'] and f'nameError "{error}"' in row['seeded'], tag
                prior = model[f'{words[0]}:14:builtin']['receipts'] if error == 'TypeError' else []
                assert row['receipts'] == prior, tag
            else:
                assert cpython[tag]['error'] is None and row['seeded'] == 'Except.ok ()', tag
                assert row['ordinary']['detail']['completion'].endswith('.Completion.normal'), tag
            assert row['ordinary']['detail']['heap'] == row['seeded_heap'], tag
            entered = [event for event in row['ordinary']['events'] if event[0] == 'enter']
            assert len(entered) == len(cpython[tag]['arrived']), tag
    for profile in ('builtin', 'preamble'):
        left, right = (f'{pin}:36:{profile}' for pin in PINS)
        assert cpython[left] == cpython[right] and model[left] == model[right]
        row = model[left]
        children = cpython[left]['children']
        assert children == [[(11, 2, ()), True], [(11, 22, ()), True], [(11, 22, (33,)), True], [(11, 22, (33, 44)), True]]
        assert cpython[left]['caught'] == ['TypeError'] * 4
        cells = row['seeded_heap']['cells']
        assert cells == [37, [11, 2, 3], [11, 22, 3], [11, 22, 33], [1, 2, 3], [11, 2, 3], [11, 22, 3], [11, 22, 33],
                         [11, 2, dict(address=None, items=[])], [11, 22, dict(address=None, items=[])],
                         [33], [11, 22, dict(address=10, items=[33])], [33, 44], [11, 22, dict(address=12, items=[33, 44])]]
        receipts = row['receipts']
        assert [r[2].split('positionalArity ')[1] for r in receipts if r[2]] == ['1 0)', '3 4)', '3 4)', '1 0)']
    alias = model['named_alias']
    assert alias['seeded'] == 'Except.ok ()' and [r[0] for r in alias['receipts']] == ['f', 'check']
    mismatch = model['named_unequal']
    assert cpython['named_unequal']['error'] == ['AssertionError', ((1, 2, (3, 4)), (1, 2, (4, 3)))]
    assert [r[0] for r in mismatch['receipts']] == ['f', '___assertEqual'] and not mismatch['tail']
    for result in (mismatch['ordinary']['detail']['completion'], mismatch['receipts'][-1][1]):
        assert 'intTuple (some 1) [3, 4]' in result and 'intTuple none [4, 3]' in result
    shortage = model['named_shortage']
    assert 'positionalArity 1 0' in shortage['seeded'] and not shortage['tail']
    assert shortage['seeded_heap']['cells'] == [37] and [r[0] for r in shortage['receipts']] == ['f']
    cutoff = model['nested_cutoff']
    assert 'directCallFuelExhausted' in cutoff['seeded'] and not cutoff['receipts'] and not cutoff['tail']
    assert cutoff['seeded_heap']['cells'] == [37, [3, 4], [1, 2, dict(address=1, items=[3, 4])]]
    other = model['other_fixed_body']
    assert other['seeded'] == 'Except.ok ()' and other['tail'] and other['marker'] == cpython['other_fixed_body']['marker'] == 11
    assert other['seeded_heap']['cells'] == [37]  # outside the guarded fresh-return profile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    report = observe(args.upstream)
    args.output.write_text(json.dumps(report, indent=2) + '\n')
    check(report)
    print(f"Passed {len(report['lean'])} CPython 3.13.5 source observations")


if __name__ == '__main__':
    main()
