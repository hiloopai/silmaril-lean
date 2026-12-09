#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential CPython 3.13.5 checks for a reached stock __index__ slot."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys
import warnings

ORDER = runpy.run_path(str(Path(__file__).with_name('check-python-linked-ordering.py')))
PROXY, OWN, BASE = ORDER['PROXY'], ORDER['OWN'], ORDER['BASE']
PIN = 'original/k-python/programs/testlists8.py'
SHA = '339d8dc15607014fa89d257f219ddd031aa11123138c304639bbdada7330944c'
CHECK = r'''
private def activeIndex {scope : Source.Scope} : State scope →
    Option (Core.Closure.Executor.State × LinkedIndex.Saved)
  | .callingAssertion invocation (.indexResult saved) _ => some (invocation.state, saved)
  | .callingAssertionFinite _ active (.indexResult saved) _ => some (active.project, saved)
  | _ => none
private def traceIndex {scope : Source.Scope} (step : State scope → List Core.Closure.Executor.Event × State scope) :
    Nat → State scope → List Core.Closure.Executor.Event × State scope × List Json
  | 0, state => ([], state, [])
  | _+1, state@(.finished ..) => ([], state, [])
  | fuel+1, state =>
    let (events, next) := step state
    let record := match events, activeIndex next with
      | [.enter (.function fn)], some (.running heap (layout := layout) frame _ _, saved) => Id.run do
        if h : 0 < layout.locals then
          let some (.linkedInstance receiver) := frame.locals ⟨0, h⟩ | return []
          let .ok (cls, some own, []) := Core.Closure.Class.instanceParts heap receiver | return []
          let some ("__index__", method) := cls.method | return []
          if fn.code.key != method.code.key then return []
          let (sequence, contents) := match saved.sequence with
            | .flatList list => (list.address, heap.flatListContents? list)
            | .tupleObject tuple => (tuple.address.getD 0, heap.flatTupleContents? saved.sequence)
            | value => (0, heap.flatTupleContents? value)
          let some contents := contents | return []
          return [Json.mkObj [("code", toJson fn.code.key), ("class", toJson cls.identity.address),
            ("receiver", toJson receiver.identity.address), ("dict", toJson own.address),
            ("sequence", toJson sequence), ("kind", toJson saved.kind.name),
            ("items", toJson (contents.map atom))]]
        else return []
      | _, _ => []
    let (tail, final, records) := traceIndex step fuel next
    (events ++ tail, final, record ++ records)
private def indexView {scope : Source.Scope} : List Core.Closure.Executor.Event × State scope × List Json → Json
  | (events, state, records) =>
    match view (events, state) with
    | output@(.obj _) => output.setObjVal! "indices" (toJson records)
    | status => status
'''
LEAN = OWN['LEAN'].replace('.message .assertionError payload', '.message _ payload').replace(
    'private def observe (tag mask', CHECK + '\nprivate def observe (tag mask').replace(
    'view (runPrefix compiled.table 512 start)', 'indexView (traceIndex (advance compiled.table) 512 start)').replace(
    'view (runPrefixFinite rows 512 start)', 'indexView (traceIndex (advanceFinite rows) 512 start)')


def oracle(source, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, PIN, 'exec', dont_inherit=True)
    entered, returns, lines, retained = [], [], [], []

    def trace(frame, event, value):
        if frame.f_code.co_filename == PIN:
            if frame.f_code is code and event == 'line':
                lines.append(frame.f_lineno)
            if frame.f_code.co_name == '__index__':
                receiver = frame.f_locals['self']
                assert vars(type(receiver))['__index__'].__code__ is frame.f_code
                if event == 'call':
                    assert not vars(receiver)
                    retained.append(receiver)
                    entered.append(frame.f_back.f_lineno)
                elif event == 'return':
                    assert retained[-1] is receiver
                    returns.append((value, dict(vars(receiver))))
        return trace

    error = None
    with warnings.catch_warnings(record=True) as notices:
        sys.settrace(trace)
        try:
            exec(code, env)
        except Exception as caught:
            error = caught
        finally:
            sys.settrace(None)
    assert len({id(obj) for obj in retained}) == len(retained)
    return {'kind': type(error).__name__ if error else 'normal', 'message': str(error) if error else None,
            'entered': entered, 'returns': returns, 'lines': lines,
            'warning': [type(n.message).__name__ for n in notices]}, error


def controls():
    cls = 'class A:\n def __index__(self):\n  self.written = 23\n  return 1\n'
    test = 'assert [3, 9][A()] == 9\n'
    return {
        'writes-and-negative': cls.replace('return 1', 'return -1') + test + test.replace('[3, 9]', '(3, 9)'),
        'list-bounds': cls.replace('return 1', 'return 2') + test,
        'tuple-bounds': cls.replace('return 1', 'return -3') + test.replace('[3, 9]', '(3, 9)'),
        'empty-list': cls + test.replace('[3, 9]', '[]'),
        'empty-tuple': cls + test.replace('[3, 9]', '()'),
        'oversized': cls.replace('return 1', f'return {1 << 80}') + test,
        'bad-return': cls.replace('return 1', 'return None') + test,
        'warning-bool': cls.replace('return 1', 'return True') + test,
        'before-call': cls + test.replace('A()', 'missing()'),
        'body-fault': cls.replace('return 1', 'return missing') + test,
        'assert-fault': cls + test.replace('== 9', '== 3'),
        'missing-slot': 'class A: pass\n' + test,
        'arity': cls.replace('(self)', '(self, extra)') + test,
        'method-alias': cls + 'B = A\ndel A\n' + test.replace('A()', 'B()'),
        'initializer-refusal': 'class A:\n def __init__(self): pass\n' + test,
        'display-refusal': cls + test.replace('[3, 9]', '[missing, 9]'),
    }


def verify(case, row, observation, error, stock):
    if case == 'display-refusal':
        assert 'expressionProfile' in row['compiler'], row
        return
    assert 'compiler' not in row, row
    PROXY['CAPTURED']['agree'](row)
    trace = row['ordinary']['indices']
    entered, returns, lines = (observation[k] for k in ('entered', 'returns', 'lines'))
    if not stock:
        PROXY['builder_missing'](row, error)
        assert not entered and not trace and not row['receipts'] and lines == [1], row
        return
    assert len(trace) == len(entered) == len(row['receipts']) == len(row['ordinary']['resumes']), row
    assert [r['code'] for r in trace] == row['ordinary']['entries'], row
    assert len({r['receiver'] for r in trace}) == len(trace) == len({r['dict'] for r in trace}), row
    if case in ('warning-bool', 'initializer-refusal'):
        assert 'unsupported' in row['ordinary']['completion'] and 'unsupported' in row['seeded'], row
        assert observation['warning'] == [], observation
        if case == 'warning-bool':
            # CPython attempts to report its deprecation, but the actual
            # recipes have no __import__ for the warning machinery.
            assert type(error) is KeyError and error.args == ('__import__',), observation
        else:
            assert type(error) is TypeError and not entered, observation
    elif case == 'arity':
        assert type(error) is TypeError and not entered and not trace and not row['receipts'], row
        assert all('positionalArity 2 1' in value for value in BASE['completions'](row)), row
    elif error is None:
        assert BASE['normal'](row), row
    elif type(error) is NameError:
        assert all(f'nameError "{error.name}"' in value for value in BASE['completions'](row)), row
    elif type(error) is AssertionError:
        assert all('assertionError' in value for value in BASE['completions'](row)), row
    else:
        assert type(error) in (TypeError, IndexError), observation
        assert row['message'] == row['ordinary']['message'] == list(map(ord, str(error))), row
    for record, (returned, writes), receipt, resumed in zip(trace, returns, row['receipts'], row['ordinary']['resumes'], strict=True):
        assert receipt[0] == '__index__' and dict(row['heap'][record['dict']]) == writes, row
        if record['items'] or record['kind'] == 'list':
            assert record['class'] < record['sequence'] < record['receiver'], row
        if type(returned) is int:
            assert type(resumed) is int and resumed == returned, row
            assert f'.int {returned}' in receipt[1] or f'.int ({returned})' in receipt[1], row
    if case.startswith('pin:'):
        n = int(case.split(':')[1])
        assert lines == [1, *range(5, n+1)] and entered == list(range(5, n+1)), observation
        assert [r['kind'] for r in trace] == ['list', 'tuple'][:max(0, n-4)], row
        assert all(r['items'] == [1, 2] for r in trace), row
    if case == 'before-call':
        assert len(row['heap']) == 3 and not trace, row  # display already allocated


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
    for source in prefixes[:2]:
        try:
            compile(source, PIN, 'exec')
        except IndentationError:
            pass
        else:
            raise AssertionError(source)
    sources = {f'pin:{n}': src.decode('ascii') for n, src in enumerate(prefixes[2:], 3)} | controls()
    jobs = [(f'{tag}/{mask}', mask, source) for tag, source in sources.items() for mask in spaces]
    observed = {tag: oracle(source, spaces[mask]) for tag, mask, source in jobs}
    rows = {}
    if not args.oracle_only:
        PROXY['CAPTURED']['model'].__globals__['LEAN'] = LEAN
        rows = PROXY['CAPTURED']['model'](jobs)
    if args.output:
        args.output.write_text(json.dumps({'sha256': SHA, 'rows': rows, 'cpython': {k: v[0] for k,v in observed.items()},
                                          'prefixes': [hashlib.sha256(p).hexdigest() for p in prefixes]}, indent=2) + '\n')
    if not args.oracle_only:
        for tag, mask, _ in jobs:
            verify(tag.split('/')[0], rows[tag], *observed[tag], mask.startswith('stock'))
        print('Prefixes 3–6: 28 admissions (16 stock normals, 12 missing-builder faults)')
        print('112 controls: actual slot, retained receiver/writes, bounds, return type, arity, first faults and refusals')


if __name__ == '__main__':
    main()
