#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay the pinned parameterized nonlocal factory and narrow unpack controls."""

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
PIN = 'tests/python/programs/original/lambda-py/python-reference/scope/nonlocal-function.py'
DIGEST = '70fa874f3fb2d79c9da3396499f563698a8feaa494b7f92af2f778e5f4e70541'


def stock(tag, source, profile, original):
    builtins = {}
    env = {'__builtins__': builtins}
    if profile == 'builtin':
        builtins.update(original)
    elif profile == 'preamble':
        env.update(original)
    entries, returns, pairs = [], [], []

    def trace(frame, event, result):
        if frame.f_code.co_filename == tag and frame.f_code.co_name != '<module>':
            if event == 'call':
                entries.append(frame.f_code.co_name)
            elif event == 'return' and type(result) is int:
                returns.append([frame.f_code.co_name, result])
            elif event == 'return' and type(result) is tuple and len(result) == 2:
                pairs.append(result)
        return trace

    previous, error = sys.gettrace(), None
    try:
        sys.settrace(trace)
        exec(compile(source, tag, 'exec', dont_inherit=True, optimize=0), env)
    except Exception as exc:
        error = [type(exc).__name__, *exc.args]
    finally:
        sys.settrace(previous)
    value, other = env.get('inc'), env.get('dec')
    identity = None
    if pairs and callable(value) and callable(other) and value.__closure__ and other.__closure__:
        identity = [value is pairs[-1][0], other is pairs[-1][1], value is not other,
                    value.__closure__[0] is other.__closure__[0], value.__closure__[0].cell_contents]
    return dict(error=error, entries=entries, returns=returns, identity=identity,
                globals={n: env.get(n) for n in ('inc', 'dec', 'marker', 'tail') if not callable(env.get(n))})


def observe(upstream):
    original = runpy.run_path(str(ROOT/'scripts/check-python-dictionary-callback.py'))['helpers'](upstream)
    raw = (upstream / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    assert len(lines := raw.splitlines(keepends=True)) == 16
    cases, hashes = {}, {}
    for n in range(1, 17):
        prefix = b''.join(lines[:n])
        hashes[n] = hashlib.sha256(prefix).hexdigest()
        try:
            ast.parse(prefix)
        except SyntaxError:
            continue
        for p in ('empty', 'builtin', 'preamble'):
            cases[f'pin:{n}:{p}'] = p, prefix.decode('ascii')

    base = b''.join(lines[:10]).decode('ascii')
    unpack = 'inc, dec = f(0)\n'
    reached = 'marker = 0\n' + base.replace('def f(x):\n', 'def f(x):\n    global marker\n    marker = x\n', 1)
    cases.update({
        'alias_signed': ('builtin', base + 'old=f\nf=5\ninc,dec=old(-3)\n___assertEqual(inc(),-2)\n'),
        'return_order': ('builtin', base.replace('return inc, dec', 'return dec, inc') + unpack
                         + '___assertEqual(inc(),-1)\n___assertEqual(dec(),0)\n'),
        'target_order': ('builtin', base + 'inc,inc=f(0)\n___assertEqual(inc(),-1)\n'),
        'short_unpack': ('empty', 'inc=7\n' + reached + '[inc] = f(5)\ntail=1\n'),
        'long_unpack': ('empty', 'inc=7\ndec=8\n' + reached + 'inc,dec,h = f(5)\ntail=1\n'),
        'entered_lookup_error': ('empty', reached.replace('    return inc, dec', '    assert missing\n    return inc, dec')
                                 + 'inc,dec=f(4)\ntail=1\n'),
        'cutoff': ('cutoff', reached + 'inc,dec=f(6)\ntail=1\n'),
        'missing_factory': ('empty', 'inc,dec=f(0)\ntail=1\n'),
        'masked_factory': ('empty', base + 'f=90\n' + unpack + 'tail=1\n'),
        'refuse_rebound_slot': ('empty', base.replace('    return inc, dec', '    inc = dec\n    return inc, dec') + unpack),
        'refuse_duplicate_return': ('empty', base.replace('return inc, dec', 'return inc, inc') + unpack),
        'refuse_scalar_tuple': ('empty', 'def f(x): return (1,2)\n' + unpack),
        'refuse_live_actual': ('empty', base + 'x=0\ninc,dec=f(x)\n'),
        'refuse_bool_actual': ('empty', base + 'inc,dec=f(True)\n'),
        'refuse_arity': ('empty', base.replace('def f(x):', 'def f(x,y):') + unpack),
        'refuse_nested_use': ('empty', base + 'def g(x): pass\ng(f(0))\n'),
        'refuse_protected_site': ('empty', base + 'try:\n    inc,dec=f(0)\nexcept NameError:\n    pass\n'),
    })
    stock_rows, lean, snippets = {}, {}, []
    for index, (tag, (profile, source)) in enumerate(cases.items()):
        stock_rows[tag] = stock(tag, source, profile, original)
        _, marker, code = PEER['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker, tag
        snippets.append(f'section\nopen Source\nprivate def p{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{tag}" "{profile}" p{index}\nend\n')
    replay = PEER['REPLAY']
    for i in range(0, len(snippets), 32):
        lean.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + PEER['LEAN'], snippets[i:i+32]))
    return dict(revision=subprocess.check_output(['git','rev-parse','HEAD'], cwd=ROOT, text=True).strip(),
                digest=DIGEST, hashes=hashes, cpython=stock_rows, lean=lean)


def check(report):
    stock, model = report['cpython'], report['lean']
    for tag, row in model.items():
        if 'compiler' not in row:
            assert row['ordinary'] == row['finite'] and row['prefix_parity'], tag
    shared = 'Silmaril.Languages.Python.Core.Closure.Value.closureTupleData [{ address := 1 }]'
    for tag, row in model.items():
        if not tag.startswith('pin:'):
            continue
        _, line, profile = tag.split(':')
        expected = stock[tag]
        if profile == 'empty' and int(line) >= 13:
            assert expected['error'] == ['NameError', "name '___assertEqual' is not defined"], tag
            assert 'nameError "___assertEqual"' in row['seeded'], tag
        else:
            assert expected['error'] is None and row['seeded'] == 'Except.ok ()', tag
            assert row['ordinary']['completion'].endswith('.Completion.normal'), tag
        assert row['heap'] == row['ordinary']['heap'] and row['globals'] == row['ordinary']['globals'], tag
        assert len(row['ordinary']['enters']) == len(expected['entries']), tag
        if int(line) < 12:
            assert not row['receipts'] and row['heap']['cells'] == [37], tag
            continue
        final = expected['identity'][-1]
        assert expected['identity'] == [True, True, True, True, final], tag
        assert row['heap'] == {'cells': [37, final, shared, shared], 'writes': []}, tag
        assert row['globals']['inc']['code'] != row['globals']['dec']['code']
        for name, addr in [('inc', 2), ('dec', 3)]:
            fn = row['globals'][name]['descriptor']
            assert 'captures := #v[{ address := 1 }]' in fn and f'closureTuple := some {{ address := {addr} }}' in fn
        receipts = row['receipts']
        assert receipts[0][0] == 'f' and '.Value.functionTuple' in receipts[0][1] and receipts[0][2] is None
        assert [r[0] for r in receipts if r[0] != '___assertEqual'] == expected['entries'], tag
        returned = [[name, int(result.split('.Value.int ')[1][:-1])] for name,result,_ in receipts if '.Value.int ' in result]
        assert returned == expected['returns'], tag
    for tag in ('alias_signed', 'return_order', 'target_order'):
        row = model[tag]
        assert stock[tag]['error'] is None and row['seeded'] == 'Except.ok ()', tag
        assert row['heap'] == row['ordinary']['heap'] and row['globals'] == row['ordinary']['globals'], tag
    for tag in ('short_unpack', 'long_unpack'):
        row = model[tag]
        assert stock[tag]['error'][0] == 'ValueError' and 'valueError' in row['seeded'], tag
        assert [r[0] for r in row['receipts']] == ['f'] and '.Value.functionTuple' in row['receipts'][0][1]
        assert row['heap'] == row['ordinary']['heap'] == {'cells':[37,5,shared,shared],'writes':[]}
        for name in ('inc', 'dec', 'marker', 'tail'):
            assert row['globals'][name] == stock[tag]['globals'][name], tag
    entered = model['entered_lookup_error']
    assert stock['entered_lookup_error']['error'][0] == 'NameError' and 'nameError "missing"' in entered['seeded']
    assert entered['globals']['marker'] == 4 and entered['globals']['inc'] is entered['globals']['tail'] is None
    assert entered['heap'] == entered['ordinary']['heap'] == {'cells':[37,4,shared,shared],'writes':[]}
    assert [r[0] for r in entered['receipts']] == ['f'] and 'nameError "missing"' in entered['receipts'][0][1]
    cutoff = model['cutoff']
    assert 'directCallFuelExhausted' in cutoff['seeded'] and not cutoff['receipts']
    assert cutoff['globals']['inc'] is cutoff['globals']['dec'] is cutoff['globals']['tail'] is None
    assert cutoff['globals']['marker'] == 6 and cutoff['heap'] == {'cells': [37,6], 'writes': []}
    for tag, error in [('missing_factory','nameError "f"'), ('masked_factory','notCallable')]:
        assert error in model[tag]['seeded'] and model[tag]['heap']['cells'] == [37], tag
    for tag, row in model.items():
        if tag.startswith('refuse_'):
            assert 'unsupported' in row.get('seeded', '') and row['heap']['cells'] == [37], tag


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
