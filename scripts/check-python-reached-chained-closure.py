#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Observe the actual returned closure, its binder, effects and first fault."""
import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
PRE = runpy.run_path(str(ROOT / 'scripts/check-python-captured-closure-pair.py'))
PIN = 'tests/python/programs/original/lambda-py/python-reference/scope/locals-function.py'
DIGEST = '0c239128ff7b336a7a065822484c83ac37aa1659d0788c06873b2c4b4b61e32b'
NAMES = ('d', 'f', 'g', 'inc', 'marker', 'later', 'tail', 'x', 'locals')


def stock(tag, source, recipe):
    code = compile(source, tag, 'exec', dont_inherit=True)
    env = dict(recipe, __builtins__=dict(recipe['__builtins__']))
    frames, delivered, previous = [], [], sys.gettrace()
    error, indexes = None, {}

    def trace(frame, event, detail):
        if frame.f_code is code and event == 'exception':
            delivered.append(frame.f_lineno)
        if frame.f_code.co_filename != tag or frame.f_code is code:
            return trace
        if event == 'call':
            indexes[frame] = len(frames)
            frames.append([frame.f_code.co_name, None, None])
        elif event == 'exception':
            values = {k: v for k, v in frame.f_locals.items() if type(v) is int}
            frames[indexes[frame]][1:] = [frame.f_lineno, values]
        elif event == 'return':
            indexes.pop(frame)
        return trace

    try:
        sys.settrace(trace)
        exec(code, env)
    except Exception as exc:
        error = [type(exc).__name__, getattr(exc, 'name', None)]
    finally:
        sys.settrace(previous)
    return dict(error=error, entries=frames, delivered=delivered,
                globals={name: env.get(name) for name in NAMES if not callable(env.get(name))})


def model(cases):
    replay, peer = PRE['REPLAY'], PRE['PEER']
    harness = PRE['harness']()
    name_line = next(line for line in harness.splitlines() if line.startswith('private def names := '))
    harness = PRE['replace_once'](harness, name_line, 'private def names := ' + json.dumps(NAMES))
    snippets = []
    for i, (key, source) in enumerate(cases.items()):
        _, marker, code = peer['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker, key
        snippets.append(f'section\nopen Source\nprivate def p{i}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{key}" "{key.rsplit("/", 1)[1]}" p{i}\nend\n')
    rows = {}
    for i in range(0, len(snippets), 28):
        rows.update(replay['run_batch'](ROOT, replay['PREAMBLE'] + harness, snippets[i:i+28]))
    return rows


def controls():
    base = ('def f(x):\n def g(y):\n  global marker\n  marker = x + y\n'
            '  return absent\n return g\n')
    return {
        'prior-store': 'd=29\n' + base + 'd=f(2)(4)\ntail=99\n',
        'first-actual': base + 'd=f(unknown)(later)\n',
        'second-actual': 'marker=0\n' + base.replace('def f(x):\n', 'def f(x):\n global marker\n marker=x\n')
                         + 'd=f(2)(later)\n',
        'factory-alias': base + 'inc=f\nf=0\nd=inc(2)(4)\n',
        'truthy-global': 'later=11\n' + base.replace('return absent', 'return later') + 'd=f(2)(4)\n',
        'ambient-captured': base.replace('return absent','return len') + 'd=f(2)(4)\n',
        'factory-fault': base.replace('return g', 'assert absent\n return g') + 'd=f(2)(later)\n',
        'callee-missing': base + 'd=missing(unknown)(later)\n',
        'binder-error': base.replace('def g(y):','def g(y, z):') + 'd=f(2)(4)\n',
        'live-second': 'later=21\n' + base.replace('def f(x):\n', 'def f(x):\n global later, f\n later=x\n f=0\n')
                       .replace('return absent', 'return y') + 'd=f(2)(later)\n',
        'locals-shadow': 'locals=31\n' + base.replace('return absent', 'return locals()') + 'd=f(2)(4)\n',
        'locals-linked': 'def locals():\n return 31\n' + base.replace('return absent', 'return locals()') + 'd=f(2)(4)\n',
    }


def verify(key, row, actual):
    assert 'compiler' not in row, (key, row)
    assert row['ordinary'] == row['finite'] and row['prefix_parity'], (key, row)
    fault = actual['error']
    ordinary = row['ordinary']
    tag = key.split('/')[0]
    if fault is None:
        assert row['seeded'] == 'Except.ok ()' and ordinary['completion'].endswith('.normal'), (key, row)
    else:
        kind, name = fault
        assert kind in ('NameError', 'TypeError'), (key, actual)
        token = f'nameError "{name}"' if kind == 'NameError' else (
            'notCallable' if tag == 'locals-shadow' else 'positionalArity 2 1')
        assert token in row['seeded'] and token in ordinary['completion'], (key, row, actual)
    assert len(ordinary['enters']) == len(actual['entries']), (key, row, actual)
    assert row['heap'] == ordinary['heap'] and row['globals'] == ordinary['globals'], (key, row)
    for name, value in actual['globals'].items():
        assert row['globals'][name] == value, (key, row, actual)
    factory = 'inc' if tag == 'factory-alias' else 'f'
    expected = [factory, factory + '()'][:len(actual['entries'])]
    assert [r[0] for r in row['receipts']] == expected, (key, row, actual)
    if tag.startswith('pin:') and int(tag.split(':')[-1]) >= 10:
        assert actual['delivered'] == [10] and actual['entries'] == [['f', None, None], ['g', 7, {'x': 2, 'y': 7, 'w': 6}]], actual
        start = int(key.split('/')[-1].startswith('stock'))
        assert row['heap']['cells'][start:start+4:2] == [2, 7], (key, row)
        assert 'Value.function' in row['receipts'][0][1] and 'nameError "locals"' in row['receipts'][1][1], (key, row)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--observe-only', action='store_true')
    args = parser.parse_args()
    recipes, _ = runpy.run_path(str(ROOT / 'scripts/check-python-fixed-keyword-collector.py'))['namespaces'](args.corpus)
    raw = (args.corpus / PIN).read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    lines, sources, hashes, incomplete = raw.splitlines(keepends=True), {}, {}, []
    for n in range(1, len(lines)+1):
        tag, prefix = f'pin:{n}', b''.join(lines[:n])
        hashes[tag] = sha256(prefix).hexdigest()
        try:
            compile(prefix, tag, 'exec', dont_inherit=True)
        except IndentationError:
            incomplete.append(tag)
        else:
            sources.update({f'{tag}/{mask}': prefix.decode() for mask in recipes})
    if not args.observe_only:
        sources.update({f'{name}/{mask}': text for name, text in controls().items()
                        for mask in ('true_empty','legacy_preamble','stock_preamble')})
    actual = {key: stock(key, source, recipes[key.rsplit('/',1)[1]]) for key,source in sources.items()}
    rows = model(sources)
    assert rows.keys() == actual.keys()
    args.output.write_text(json.dumps(dict(rows=rows, cpython=actual, prefixes=hashes, incomplete=incomplete), indent=2)+'\n')
    if not args.observe_only:
        for key in rows:
            verify(key, rows[key], actual[key])
    print(f'{len(hashes)} physical prefixes ({len(incomplete)} incomplete), {len(rows)} observed rows')


if __name__ == '__main__':
    main()
