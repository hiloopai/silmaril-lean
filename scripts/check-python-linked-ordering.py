#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Physical prefixes and reached evidence for checked linked ordering."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

OWN = runpy.run_path(str(Path(__file__).with_name('check-python-class-own-membership.py')))
PROXY = OWN['PROXY']
BASE = OWN['BASE']
PIN = 'original/k-python/programs/testbools7.py'
SHA = 'f7c806a4a0324488be3805b5d2ae1f4aeb68ded3c7ac2ccac984413ba7178bc9'
CHECK = r'''
private def activeAssertion {scope : Source.Scope} : State scope → Option Core.Closure.Executor.State
  | .callingAssertion invocation _ _ => some invocation.state
  | .callingAssertionFinite _ active _ _ => some active.project
  | _ => none
private def tracedOrder {scope : Source.Scope} (step : State scope → List Core.Closure.Executor.Event × State scope) :
    Nat → State scope → List Core.Closure.Executor.Event × State scope × List (List Nat)
  | 0, state => ([], state, [])
  | _+1, state@(.finished ..) => ([], state, [])
  | fuel+1, state =>
    let (events, next) := step state
    let record := match events, activeAssertion next with
      | [.enter (.function fn)], some (.running heap (layout := layout) frame _ _) =>
        if h : 1 < layout.locals then
          match frame.locals ⟨0, Nat.zero_lt_of_lt h⟩, frame.locals ⟨1, h⟩ with
          | some (.linkedInstance receiver), some (.linkedInstance argument) =>
            match Core.Closure.Class.instanceParts heap receiver, Core.Closure.Class.instanceParts heap argument with
            | .ok (owner, some own, []), .ok (other, some theirs, []) =>
              if owner.identity == other.identity then
                [[fn.code.key, receiver.identity.address, argument.identity.address, own.address, theirs.address]]
              else []
            | _, _ => []
          | _, _ => []
        else []
      | _, _ => []
    let (tail, final, records) := tracedOrder step fuel next
    (events ++ tail, final, record ++ records)
private def orderView {scope : Source.Scope} : List Core.Closure.Executor.Event × State scope × List (List Nat) → Json
  | (events, state, records) =>
    match view (events, state) with
    | output@(.obj _) => output.setObjVal! "operands" (toJson records)
    | status => status
'''
LEAN = OWN['LEAN'].replace('private def observe (tag mask', CHECK + '\nprivate def observe (tag mask').replace(
    'view (runPrefix compiled.table 512 start)', 'orderView (tracedOrder (advance compiled.table) 512 start)').replace(
    'view (runPrefixFinite rows 512 start)', 'orderView (tracedOrder (advanceFinite rows) 512 start)')


def cpython(source, initial):
    builtins = dict(initial['__builtins__'])
    env = dict(initial, __builtins__=builtins)
    code = compile(source, PIN, 'exec', dont_inherit=True)
    calls, lines = [], []

    def trace(frame, event, value):
        if frame.f_code.co_filename == PIN:
            if frame.f_code is code and event == 'line':
                lines.append(frame.f_lineno)
            if frame.f_code.co_name in ('__lt__', '__gt__'):
                receiver, other = frame.f_locals['self'], frame.f_locals['other']
                assert receiver is not other
                if event == 'call':
                    assert not vars(receiver) and not vars(other)
                if event == 'return':
                    calls.append((frame.f_code.co_name, value, dict(vars(receiver)), dict(vars(other)), receiver, other))
        return trace

    error = None
    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as caught:
        error = caught
    finally:
        sys.settrace(None)
    # Retain the actual objects until both method entries have been compared.
    assert len({id(obj) for call in calls for obj in call[4:]}) == 2 * len(calls)
    return env, error, [call[:4] for call in calls], lines


def observed(row, stock, oracle, directions, allocated, reached=None):
    _, error, calls, lines = oracle
    assert 'compiler' not in row, row
    PROXY['CAPTURED']['agree'](row)
    trace = row['ordinary']['operands']
    if not stock:
        PROXY['builder_missing'](row, error)
        assert lines == [1] and not calls and not trace and not row['receipts'], row
        return
    if reached is not None:
        assert lines == reached, (oracle, row)
    if error is None:
        assert BASE['normal'](row), row
    elif type(error) is AssertionError:
        assert all('assertionError' in value for value in BASE['completions'](row)), row
    else:
        assert type(error) is NameError, error
        assert all(f'nameError "{error.name}"' in value for value in BASE['completions'](row)), row
    assert len(trace) == len(directions) == len(calls) == len(row['receipts']), row
    assert row['ordinary']['entries'] == [entry[0] for entry in trace], row
    assert len(row['ordinary']['resumes']) == len(trace), row
    assert len(row['heap']) == allocated, row
    assert len({obj for entry in trace for obj in entry[1:3]}) == 2 * len(trace), row
    assert len({obj for entry in trace for obj in entry[3:]}) == 2 * len(trace), row
    for (code, receiver, other, own, theirs), reflected, (method, value, writes, _), receipt, resumed in zip(
            trace, directions, calls, row['receipts'], row['ordinary']['resumes'], strict=True):
        assert (receiver > other) == reflected, (trace, directions, code)
        boolean = '.bool ' + str(value).lower()
        assert receipt[0] == method and receipt[1].endswith(boolean + ')'), row
        assert resumed.endswith(boolean), row
        assert dict(row['heap'][own]) == writes and row['heap'][theirs] == [], row


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA
    spaces, _ = PROXY['CAPTURED']['FIXED']['namespaces'](args.corpus)
    lines = raw.splitlines(keepends=True)
    prefixes = [b''.join(lines[:n]) for n in range(1, len(lines)+1)]
    for source in prefixes[:2]:
        try:
            compile(source, PIN, 'exec')
        except SyntaxError:
            pass
        else:
            raise AssertionError(source)
    sources = {f'pin:{n}': src.decode('ascii') for n, src in enumerate(prefixes[2:], 3)}
    lt = 'class A:\n def __lt__(self, other):\n  self.left = 19\n  return True\n'
    gt = lt.replace('__lt__', '__gt__').replace('left', 'right')
    sources.update({
        'opposite': gt + 'assert A() < A()\nassert A() > A()\n',
        'store': lt + 'assert A() < A()\nassert A() > A()\n',
        'false': gt.replace('return True', 'return False') + 'assert A() < A()\nassert A() > A()\n',
        'left-fault': lt + 'assert missingLeft() < missingRight()\n',
        'right-fault': lt + 'assert A() < missingRight()\n',
        'different': lt + 'class B: pass\nassert A() < B()\n',
        'initializer': 'class A:\n def __init__(self): pass\nassert A() < A()\n',
        'unsupported-return': lt.replace('return True', 'return NotImplemented') + 'assert A() < A()\n',
        'unsupported-msg': lt + 'assert A() < A(), "outside the selected profile"\n',
    })
    jobs = [(f'{tag}/{mask}', mask, source) for tag, source in sources.items() for mask in spaces]
    PROXY['CAPTURED']['model'].__globals__['LEAN'] = LEAN
    rows = PROXY['CAPTURED']['model'](jobs)
    cpython_rows = {}
    for tag, mask, source in jobs:
        row = rows[tag]
        case, _ = tag.split('/')
        stock = mask.startswith('stock')
        oracle = cpython(source, spaces[mask])
        _, error, calls, reached = oracle
        cpython_rows[tag] = {'kind': 'normal' if error is None else type(error).__name__,
                             'message': str(error) if error is not None else None,
                             'method_returns': calls, 'module_lines': reached}
        if case in ('unsupported-return', 'unsupported-msg'):
            assert ('moduleClassProfile' if case == 'unsupported-return' else 'assertionMessage') in row['compiler'], row
        elif case in ('different', 'initializer') and stock:
            if case == 'different':
                assert oracle[1] is None and oracle[2] == [('__lt__', True, {'left': 19}, {})], oracle
            else:
                assert type(oracle[1]) is TypeError and not oracle[2], oracle
            assert not row['ordinary']['entries'] and not row['receipts'], row
            assert 'unsupportedClass' in row['ordinary']['completion'] and 'unsupported' in row['seeded'], row
        elif case.startswith('pin:'):
            n = int(case.split(':')[1])
            entered = max(0, n-4)
            observed(row, stock, oracle, [False, True][:entered], 2 + 4*entered, [1, *range(5, n+1)])
        else:
            directions, allocated = {
                'opposite': ([True, False], 10), 'store': ([False, True], 10), 'false': ([True], 6),
                'left-fault': ([], 2), 'right-fault': ([], 4), 'different': ([], 0), 'initializer': ([], 0),
            }[case]
            observed(row, stock, oracle, directions, allocated)
    print('Physical prefixes 3–6 × seven actual recipes; two CPython syntax refusals before the complete class')
    print('63 ordering controls: exact operands, direct/reflected receivers, first faults, writes and refusals')
    if args.output:
        args.output.write_text(json.dumps({'sha256': SHA, 'rows': rows, 'cpython': cpython_rows,
                                          'prefixes': [hashlib.sha256(p).hexdigest() for p in prefixes]},
                                          indent=2) + '\n')


if __name__ == '__main__':
    main()
