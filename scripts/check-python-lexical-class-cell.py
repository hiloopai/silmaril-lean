#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the live lexical cell against stock CPython, not instance __class__."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
OWN = runpy.run_path(str(HERE / 'check-python-class-own-membership.py'))
PROXY = OWN['PROXY']
BASE = OWN['BASE']
PIN = 'original/k-python/programs/testscope11.py'
SHA = '213a41a2c5b51768b9a059bf78a74e5ccecedc314199ac7d6b9541df2cff3fb0'
TRACE = r'''
private def activeMethod {scope : Source.Scope} : State scope → Option Core.Closure.Executor.State
  | .calling invocation _ => some invocation.state
  | .callingFinite _ active _ => some active.project
  | _ => none
private def traceCell {scope : Source.Scope} (step : State scope → List Core.Closure.Executor.Event × State scope) :
    Nat → State scope → List Core.Closure.Executor.Event × State scope × List Json
  | 0, state => ([], state, [])
  | _+1, state@(.finished ..) => ([], state, [])
  | fuel+1, state =>
    let (events, next) := step state
    let record := match events, activeMethod next with
      | [.enter (.function fn)], some (.running heap (layout := layout) frame _ _) => Id.run do
        let [cell] := fn.captures.toList | return []
        let some (some (.linkedClass cls)) := heap.lookup cell | return []
        if inBounds : 0 < layout.locals then
          let some (.linkedInstance receiver) := frame.locals ⟨0, inBounds⟩ | return []
          let .ok (_, some dictionary, fields) := Core.Closure.Class.instanceParts heap receiver | return []
          return [Json.mkObj [("code", toJson fn.code.key), ("cell", toJson cell.address),
            ("receiver", toJson receiver.identity.address), ("dictionary", toJson dictionary.address),
            ("class", toJson receiver.classId.address), ("lexical", toJson cls.identity.address),
            ("shadow", (Core.Closure.Class.ownedField cls "__class__").elim Json.null atom),
            ("fields", toJson (fields.map fun (key, value) => [atom key, atom value])),
            ("frame", toJson ((List.finRange layout.captures).map fun i => (frame.captures i).address))]]
        else return []
      | _, _ => []
    let (tail, final, records) := traceCell step fuel next
    (events ++ tail, final, record ++ records)
private def cellView {scope : Source.Scope} : List Core.Closure.Executor.Event × State scope × List Json → Json
  | (events, state, records) =>
    match view (events, state) with
    | output@(.obj _) => output.setObjVal! "cellEntries" (toJson records)
    | status => status
'''
LEAN = OWN['LEAN'].replace('"C", "Parent", "Child", "Meta"', '"A", "B", "saved", "Expected"').replace(
    'private def observe (tag mask', TRACE + '\nprivate def observe (tag mask').replace(
    'view (runPrefix compiled.table 512 start)', 'cellView (traceCell (advance compiled.table) 512 start)').replace(
    'view (runPrefixFinite rows 512 start)', 'cellView (traceCell (advanceFinite rows) 512 start)')


def python_run(source, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, PIN, 'exec', dont_inherit=True)
    frames, lines, retained = [], [], []

    def trace(frame, event, value):
        if frame.f_code.co_filename != PIN:
            return trace
        if frame.f_code is code and event == 'line':
            lines.append(frame.f_lineno)
        if frame.f_code.co_name == 'foo':
            args = frame.f_locals
            lexical = args.get('__class__')
            self = args['self']
            if lexical is not None:
                assert lexical is type(self)
                method = vars(lexical)['foo']
                assert method.__code__ is frame.f_code and method.__code__.co_freevars == ('__class__',)
                cell, = method.__closure__
                assert cell.cell_contents is lexical
            if event == 'call':
                retained.append(self)
                shadow = vars(type(self)).get('__class__')
                if shadow is not None:
                    assert self.__class__ is shadow and self.__class__ is not lexical
                frames.append({'lexical': lexical is not None, 'shadow': shadow,
                               'fields': dict(vars(self)), 'liveGlobalIsLexical': env.get('A') is lexical})
            if event == 'return':
                assert self is retained[-1]
                frames[-1]['writes'] = dict(vars(self))
                frames[-1]['returnsLexical'] = lexical is not None and value is lexical
        return trace

    error = None
    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as caught:
        error = caught
    finally:
        sys.settrace(None)
    return env, error, frames, lines


def controls():
    cls = 'class A:\n __class__ = 17\n def foo(self):\n  self.side = 9\n  assert __class__ is A\n'
    setup = cls + 'saved = A\n'
    return {
        'alias-return': cls.replace('is A', 'is saved') + '  return __class__\n' +
                        'saved = A\nclass B: pass\nA = B\nsaved().foo()\n',
        'rebind': setup + 'class B: pass\nA = B\nsaved().foo()\nmarker = 7\n',
        'unbound': setup + 'del A\nsaved().foo()\nmarker = 7\n',
        'two-cells': cls + 'A().foo()\n' + cls.replace('class A:', 'class B:').replace('is A', 'is B') + 'B().foo()\n',
        'missing-field': setup + 'saved().missing()\nmarker = 7\n',
        'missing-callee': setup + 'missing().foo()\nmarker = 7\n',
        'shadow-attribute': cls + '  assert self.__class__ is A\nA().foo()\nmarker = 7\n',
        'no-cell': 'class A:\n def foo(self): pass\nA().foo()\n',
        'implicit-super': 'class A:\n def foo(self):\n  super()\nA().foo()\n',
    }


def cell_view(row, oracle):
    _, error, frames, _ = oracle
    PROXY['CAPTURED']['agree'](row)
    trace = row['ordinary']['cellEntries']
    assert error is None or frames, (oracle, row)
    assert len(row['receipts']) == len(trace) == len(frames), row
    assert row['ordinary']['entries'] == [f['code'] for f in trace], row
    assert len(row['ordinary']['resumes']) == len(trace), row
    for reached, expected, receipt, resumed in zip(trace, frames, row['receipts'], row['ordinary']['resumes'], strict=True):
        assert expected['lexical'] and reached['class'] == reached['lexical'] and reached['receiver'] != reached['class'], row
        assert reached['frame'] == [reached['cell']] and reached['lexical'] != reached['cell'], row
        assert reached['shadow'] == expected['shadow'] and reached['fields'] == [], row
        assert not expected['fields'], row
        assert row['heap'][reached['cell']]['class'] == reached['lexical'], row
        assert dict(row['heap'][reached['dictionary']]) == expected['writes'], row
        assert receipt[0] == 'foo', row
        if expected['returnsLexical']:
            identity = f'identity := {{ address := {reached["lexical"]} }}'
            assert all('linkedClass' in value and identity in value for value in (receipt[1], resumed)), row
        elif error is None:
            assert receipt[1].endswith('Value.none)') and resumed.endswith('Value.none'), row
    return trace


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--oracle-only', action='store_true')
    args = parser.parse_args()
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA
    spaces, _ = PROXY['CAPTURED']['FIXED']['namespaces'](args.corpus)
    lines = raw.splitlines(keepends=True)
    prefixes = [b''.join(lines[:n]) for n in range(1, len(lines)+1)]
    try:
        compile(prefixes[0], PIN, 'exec')
    except IndentationError:
        pass
    else:
        raise AssertionError('prefix 1 should be incomplete')
    sources = {f'pin:{n}': src.decode('ascii') for n, src in enumerate(prefixes[1:], 2)} | controls()
    jobs = [(f'{tag}/{mask}', mask, source) for tag, source in sources.items() for mask in spaces]
    cpython = {tag: python_run(source, spaces[mask]) for tag, mask, source in jobs}
    results = {tag: [type(err).__name__ if err else 'normal', str(err) if err else None, frames, reached]
               for tag, (_, err, frames, reached) in cpython.items()}
    rows = {}
    assert all(cpython[f'pin:5/{mask}'][2] == [{'lexical': True, 'shadow': 5, 'fields': {},
        'liveGlobalIsLexical': True, 'writes': {}, 'returnsLexical': False}] for mask in spaces if mask.startswith('stock'))
    if not args.oracle_only:
        PROXY['CAPTURED']['model'].__globals__['LEAN'] = LEAN
        rows = PROXY['CAPTURED']['model'](jobs)
        for tag, mask, _ in jobs:
            row = rows[tag]
            case, _ = tag.split('/')
            oracle = cpython[tag]
            env, error, frames, reached = oracle
            if case in ('pin:2', 'implicit-super'):
                assert 'moduleClassProfile' in row['compiler'], row
                continue
            assert 'compiler' not in row, (tag, row)
            PROXY['CAPTURED']['agree'](row)
            if not mask.startswith('stock'):
                PROXY['builder_missing'](row, error)
                assert not frames and reached == [1] and not row['receipts'], row
                continue
            if case == 'no-cell':
                assert error is None and frames and not row['receipts'] and not row['ordinary']['entries'], row
                assert 'unsupportedClass' in row['ordinary']['completion'], row
                continue
            if case in ('missing-field', 'missing-callee'):
                assert type(error) is (AttributeError if case == 'missing-field' else NameError), oracle
                needle = 'attributeError' if case == 'missing-field' else 'nameError "missing"'
                assert all(needle in c for c in BASE['completions'](row)), row
                assert not frames and not row['ordinary']['entries'] and not row['receipts'], row
                assert len(row['heap']) == (5 if case == 'missing-field' else 3), row
                continue
            if case == 'shadow-attribute':
                assert type(error) is AssertionError and 'marker' not in env and frames[0]['writes'] == {'side': 9}, oracle
                assert all('unsupportedStockClassReceiver' in c for c in BASE['completions'](row)), row
                entry, = row['ordinary']['cellEntries']
                assert row['ordinary']['entries'] == [entry['code']] and not row['receipts'], row
                assert dict(row['heap'][entry['dictionary']]) == {'side': 9}, row
                continue
            entries = cell_view(row, oracle)
            if case.startswith('pin:'):
                assert len(entries) == (1 if case == 'pin:5' else 0) and BASE['normal'](row), row
                assert len(row['heap']) == 3 + 2 * len(entries) and row['globals']['A']['class'] == 2, row
                assert row['heap'][1] == row['globals']['A'], row
            elif case == 'alias-return':
                assert BASE['normal'](row) and env['saved'] is not env['A'] and frames[0]['returnsLexical'], oracle
                assert row['globals']['saved']['class'] == entries[0]['lexical'] != row['globals']['A']['class'], row
            elif case == 'two-cells':
                assert BASE['normal'](row) and len(entries) == 2 and entries[0]['cell'] != entries[1]['cell'], row
            else:
                needle = 'assertionError' if case == 'rebind' else 'nameError "A"'
                assert type(error) is (AssertionError if case == 'rebind' else NameError) and 'marker' not in env, oracle
                assert all(needle in c for c in BASE['completions'](row)) and row['globals']['marker'] is None, row
                assert len(entries) == 1 and needle in row['receipts'][0][1], row
        print('Physical prefixes 3–5: 21 admissions (12 normals, nine missing-builder faults); prefix 2 still refuses')
        print('63 lexical-cell controls: true captures, global rebind/read faults, reached writes and no false entry')
    if args.output:
        args.output.write_text(json.dumps({'sha256': SHA, 'prefixes': [hashlib.sha256(p).hexdigest() for p in prefixes],
                                          'rows': rows, 'cpython': results}, indent=2) + '\n')


if __name__ == '__main__':
    main()
