#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Checked ordinary function attributes, aliases and reached helper calls."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys
import types

OWN = runpy.run_path(str(Path(__file__).with_name('check-python-class-own-membership.py')))
PROXY, BASE = OWN['PROXY'], OWN['BASE']
PINS = {
    'func_attr.py': 'd594aba26866bb006b7ba1f5b94c8db2a151895501a36c9ee93b418d1c37a090',
}
# An executor-store check, not a source program or synthetic frame receipt.
CORE = r'''
private def sameCodeObjects : Bool := Id.run do
  let code : Core.Closure.CodeRef := ⟨3, ⟨0, 0, 0⟩⟩
  let template := Core.Closure.Function.ofCaptureList code [] rfl
  let (first, heap) := Core.Closure.FunctionAttributes.create .empty template
  let (second, heap) := Core.Closure.FunctionAttributes.create heap template
  let copied := first
  let .ok heap := Core.Closure.FunctionAttributes.write heap (.function copied) "example" (.int 22) | return false
  let .ok (.int 22) := Core.Closure.FunctionAttributes.read heap first "example" | return false
  let .error (.defined (.raisedInstance (.message .attributeError _))) :=
    Core.Closure.FunctionAttributes.read heap second "example" | return false
  return first.code == second.code && first.captures.toList == second.captures.toList &&
    first.attributeSlot != second.attributeSlot
#guard sameCodeObjects
'''
LEAN = OWN['LEAN'].replace('"C", "Parent", "Child", "Meta"', '"f", "g", "saved", "actual", "alias"').replace(
    '.message .assertionError payload', '.message .attributeError payload').replace(
    '("code", toJson fn.code.key), ("cells",',
    '("code", toJson fn.code.key), ("attributes", toJson (fn.attributeSlot.map (·.address))), ("cells",').replace(
    'private def observe (tag mask', CORE + '\nprivate def observe (tag mask')


def oracle(source, label, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, label, 'exec', dont_inherit=True)
    calls, lines, returns = [], [], []

    def trace(frame, event, value):
        if frame.f_code.co_filename != label:
            return trace
        if frame.f_code is code:
            if event == 'line':
                lines.append(frame.f_lineno)
        elif event == 'call':
            calls.append(frame.f_code.co_name)
        elif event == 'return':
            returns.append(value)
        return trace

    error = None
    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as caught:
        error = caught
    finally:
        sys.settrace(None)
    fn = {name: value for name, value in env.items()
          if inspect_function(value) and value.__code__.co_filename == label}
    identities = {}
    bindings = {n: {'id': identities.setdefault(id(v), len(identities)), 'fields': vars(v)} for n, v in fn.items()}
    return error, {'error': type(error).__name__ if error else None, 'message': str(error) if error else None,
                   'lines': lines, 'calls': calls, 'returns': returns, 'bindings': bindings}


def inspect_function(value):
    return type(value) is types.FunctionType


def controls():
    definition = 'def f(): return f.x\n'
    assert_call = '___assertEqual(f(), 22)\n'
    return {
        'alias': definition + 'alias = f\nalias.x = 22\n' + assert_call,
        'update': definition + 'f.x = 5\nalias = f\nalias.x = 22\n' + assert_call,
        'aliases-live-global': definition + 'saved = f\nsaved.x = 7\ndef g(): return g.x\ng.x = 22\nf = g\n' + assert_call.replace('f()', 'saved()'),
        'lambda-alias': 'g = lambda: 0\nalias = g\nalias.x = 22\ndef f(): return g.x\n' + assert_call,
        'missing-attribute': definition + 'def g(): return 0\ng.x = 22\n' + assert_call,
        'rhs-first': definition + 'del f\nf.x = missing\n' + assert_call,
        'missing-target': definition + 'del f\nf.x = 22\n' + assert_call,
        'missing-live-read': definition + 'saved = f\nf.x = 22\ndel f\n' + assert_call.replace('f()', 'saved()'),
        'helper-shadow': definition + 'f.x = 22\n___assertEqual = 8\n' + assert_call,
        'live-shadow': definition + 'saved = f\nsaved.x = 9\nf = 3\nf.x = 22\n' + assert_call,
        'reserved': definition + 'f.__doc__ = 22\n',
        'false-after-read': definition + 'f.x = 21\n' + assert_call,
    }


def verify(case, row, error, reached):
    if case == 'reserved':
        assert 'statementProfile' in row['compiler'], row
        return
    assert 'compiler' not in row, (case, row)
    PROXY['CAPTURED']['agree'](row)
    events = row['ordinary']['entries']
    assert len(events) == len(reached['calls']) == len(row['ordinary']['resumes']), (case, row)
    if case == 'live-shadow':
        assert type(error) is AttributeError and not events and not row['receipts'], row
        assert all('unsupported' in completion for completion in BASE['completions'](row)), row
    elif error is None:
        assert BASE['normal'](row), (case, row)
    elif type(error) is NameError:
        assert all(f'nameError "{error.name}"' in completion for completion in BASE['completions'](row)), (case, row)
    elif type(error) is AttributeError:
        assert row['ordinary']['message'] == row['message'] == list(map(ord, str(error))), row
    elif type(error) is AssertionError:
        assert case == 'false-after-read' and reached['returns'] == row['ordinary']['resumes'] == [21], row
        assert 'unequalIntegers 21 22' in row['ordinary']['completion'], row
        assert 'AssertionArgument.integerPair 21 22' in row['seeded'], row
        assert len(row['receipts']) == 2 and row['receipts'][1][0] == '___assertEqual', row
        assert 'AssertionArgument.integerPair 21 22' in row['receipts'][1][1], row
    elif case == 'helper-shadow' and type(error) is TypeError:
        assert all('notCallable' in completion for completion in BASE['completions'](row)), row
        assert row['ordinary']['resumes'] == [22], row
    else:
        raise AssertionError((case, error))
    receipts = row['receipts']
    if not events:
        assert not receipts, (case, row)
    elif error is None:
        assert len(receipts) == 2 and receipts[1][0] == '___assertEqual', row
        (resumed,) = row['ordinary']['resumes']
        assert resumed == reached['returns'][0] and f'.int {resumed})' in receipts[0][1], row
    else:
        assert receipts and receipts[0][0] == ('saved' if case == 'missing-live-read' else 'f'), row
    touched = {}
    for name, expected in reached['bindings'].items():
        value = row['globals'].get(name)
        if not isinstance(value, dict) or 'attributes' not in value:
            assert not ('x' in expected['fields']), (case, name, row)
            continue
        slot = value['attributes']
        if slot is not None:
            assert dict(row['heap'][slot]) == expected['fields'], (case, name, row)
            touched[name] = (slot, expected['id'])
        else:
            assert not expected['fields'], (case, name, row)
    for first, a in touched.values():
        for second, b in touched.values():
            assert (first == second) == (a == b), (case, row)
    if case == 'lambda-alias':
        assert touched['alias'] == touched['g'] and row['globals']['g']['code'] not in events, row
    if case == 'aliases-live-global':
        assert touched['saved'] != touched['g'] and touched['f'] == touched['g'], row
        assert not events or events == [row['globals']['saved']['code']], row


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    spaces, _ = PROXY['CAPTURED']['FIXED']['namespaces'](args.corpus)
    sources, hashes = {}, {}
    for pin, digest in PINS.items():
        raw = (args.corpus / 'tests/python/programs/original/lambda-py/python-reference/functions' / pin).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines)+1):
            prefix = b''.join(lines[:n]); key = f'{pin}:{n}'
            hashes[key] = hashlib.sha256(prefix).hexdigest()
            if n == 1:
                try:
                    compile(prefix, pin, 'exec')
                except IndentationError:
                    continue
                raise AssertionError(prefix)
            sources[key] = prefix.decode('ascii')
    sources.update(controls())
    jobs = [(f'{tag}/{mask}', mask, source) for tag, source in sources.items() for mask in spaces]
    observations = {tag: oracle(source, tag.split('/')[0].split(':')[0], spaces[mask]) for tag, mask, source in jobs}
    for initial in spaces.values():
        env = dict(initial, __builtins__=dict(initial['__builtins__']))
        exec(compile('def make(): return lambda: 0\nf = make()\ng = make()\na = f\na.example = 22\n',
                     'same-code', 'exec'), env)
        f, g, alias = (env[n] for n in ('f', 'g', 'a'))
        assert f.__code__ is g.__code__ and f is not g and f is alias and f.example == 22 and not vars(g)
    PROXY['CAPTURED']['model'].__globals__['LEAN'] = LEAN
    rows = PROXY['CAPTURED']['model'](jobs)
    if args.output:
        args.output.write_text(json.dumps({'prefixes': hashes, 'rows': rows,
                                          'cpython': {k: v[1] for k, v in observations.items()}}, indent=2) + '\n')
    for tag, _, _ in jobs:
        verify(tag.split('/')[0], rows[tag], *observations[tag])
    print('func_attr.py physical prefixes 4–7 now admitted; only the four helper-bearing recipes complete the full pin')
    print('84 controls plus same-code separate allocations')


if __name__ == '__main__':
    main()
