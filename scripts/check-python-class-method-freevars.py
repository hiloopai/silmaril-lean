#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Observe the actual unbound function and code reached by a class metadata test."""

import argparse
import dis
import hashlib
import inspect
import json
from pathlib import Path
import runpy
import sys

OWN = runpy.run_path(str(Path(__file__).with_name('check-python-class-own-membership.py')))
PROXY, BASE = OWN['PROXY'], OWN['BASE']
PIN = 'original/k-python/programs/testscope9.py'
SHA = '51976523145bb1baa1dc893e70342ecabe37a4a028eaedc49253c5469f6cf5f2'
TRACE = r'''
private def traceFreevars {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (step : State scope → List Core.Closure.Executor.Event × State scope) :
    Nat → State scope → List Core.Closure.Executor.Event × State scope × List Json
  | 0, state => ([], state, [])
  | _+1, state@(.finished ..) => ([], state, [])
  | fuel+1, state =>
    let (events, next) := step state
    let records := match state with
      | .ready session (.methodFreevars test :: _) =>
        let result := match MethodFreevars.inspect table session.heap session.readLiveName test with
          | .ok (fn, names) => [("code", toJson fn.code.key), ("names", toJson names),
              ("captures", toJson (fn.captures.toList.map (·.address)))]
          | .error (.receiver failure) => [("receiverFailure", toJson (reprStr failure))]
          | .error (.metadata failure) => [("metadataFailure", toJson (reprStr failure))]
          | .error .assertion => []
        let frontier := match next with
          | .ready reached _ | .finished reached _ => reached.heap.next
          | _ => 0
        [Json.mkObj (result ++ [("before", toJson session.heap.next), ("after", toJson frontier),
          ("events", toJson events.length)])]
      | _ => []
    let (tail, final, snapshots) := traceFreevars table step fuel next
    (events ++ tail, final, records ++ snapshots)
private def freevarsView {scope : Source.Scope} : List Core.Closure.Executor.Event × State scope × List Json → Json
  | (events, state, records) =>
    match view (events, state) with
    | output@(.obj _) => output.setObjVal! "metadata" (toJson records)
    | status => status
'''
LEAN = OWN['LEAN'].replace('"C", "Parent", "Child", "Meta"', '"A", "B", "Parent", "Child", "Meta"').replace(
    '.message .assertionError payload', '.message .attributeError payload').replace(
    'private def observe (tag mask', TRACE + '\nprivate def observe (tag mask').replace(
    'view (runPrefix compiled.table 512 start)',
    'freevarsView (traceFreevars compiled.table (advance compiled.table) 512 start)').replace(
    'view (runPrefixFinite rows 512 start)',
    'freevarsView (traceFreevars rows.project (advanceFinite rows) 512 start)')


def cpython(source, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, PIN, 'exec', dont_inherit=True)
    instructions = list(dis.get_instructions(code))
    reads = {}
    for i, ins in enumerate(instructions):
        if ins.opname == 'LOAD_ATTR' and ins.argval == 'co_freevars':
            root, member, metadata = instructions[i-3:i]
            assert root.opname == 'LOAD_NAME' and member.opname == 'LOAD_ATTR' and metadata.argval == '__code__'
            reads[ins.offset] = (root.argval, member.argval)
    calls, observed, lines = [], [], []

    def instruction(reached_code, offset):
        if offset not in reads:
            return
        assert reached_code is code
        root, member = reads[offset]
        cls = env[root]
        # The preceding LOAD_ATTRs succeeded. With these stock descriptors,
        # repeating the lookup for observation has no effects and selects the same function.
        assert type(cls) is type
        method = getattr(cls, member)
        assert inspect.isfunction(method)
        stored = next(vars(base)[member] for base in cls.__mro__ if member in vars(base))
        assert method is stored
        actual_code = method.__code__
        names = actual_code.co_freevars
        assert type(names) is tuple and names == tuple(sorted(names))
        observed.append({'tuple': list(names), 'sameCall': any(fn is method and fn.__code__ is actual_code for fn in calls)})

    def trace(frame, event, _):
        if frame.f_code.co_filename != PIN:
            return trace
        if frame.f_code is code and event == 'line':
            lines.append(frame.f_lineno)
        elif event == 'call' and frame.f_code.co_name == 'a':
            receiver = frame.f_locals['self']
            cls = type(receiver)
            bound = receiver.a
            assert bound.__self__ is receiver and bound.__func__ is vars(cls)['a']
            assert bound.__func__.__code__ is frame.f_code
            if '__class__' in frame.f_code.co_freevars:
                (cell,) = bound.__func__.__closure__
                assert cell.cell_contents is frame.f_locals['__class__'] is cls
            calls.append(bound.__func__)
        return trace

    error = None
    monitor = sys.monitoring
    tool = monitor.PROFILER_ID
    monitor.use_tool_id(tool, 'class-method-freevars')
    monitor.register_callback(tool, monitor.events.INSTRUCTION, instruction)
    monitor.set_local_events(tool, code, monitor.events.INSTRUCTION)
    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as caught:
        error = caught
    finally:
        sys.settrace(None)
        monitor.set_local_events(tool, code, 0)
        monitor.register_callback(tool, monitor.events.INSTRUCTION, None)
        monitor.free_tool_id(tool)
    return error, calls, observed, lines


def fixtures():
    lexical = 'class A:\n def a(self):\n  assert __class__ is A\n'
    test = 'assert "__class__" in A.a.__code__.co_freevars\n'
    return {
        'no-call-empty': 'class A:\n def a(self): assert False\n' + test.replace(' in ', ' not in '),
        'different-code': lexical + 'A().a()\nclass B:\n def a(self): assert False\nA = B\n' + test.replace(' in ', ' not in '),
        'alias-deleted': lexical + 'A().a()\nsaved = A\ndel A\n' + test.replace('A.a', 'saved.a'),
        'unbound': lexical + 'del A\n' + test,
        'scalar-member': lexical + 'A().a()\nclass B: a = 7\nA = B\n' + test,
        'before-method-shadow': 'class A:\n a = 7\n def a(self): pass\n' + test.replace(' in ', ' not in '),
        'after-method-shadow': 'class A:\n def a(self): pass\n a = 7\n' + test,
        'missing-member': lexical + 'class B: pass\nA = B\n' + test,
        'scalar-root': lexical + 'A = 5\n' + test,
        'false-membership': lexical + test.replace('"__class__"', '"different"'),
        'call-fault': lexical + '  assert False\nA().a()\n' + test,
        'before-call': lexical + 'missing().a()\n' + test,
        'inherited': lexical + 'class B(A): pass\nA = B\n' + test,
        'namespace-shadow': '__class__ = 44\n' + lexical.replace(' def a', ' __class__ = 55\n def a') + test,
    }


def verification(case, row, oracle, stock):
    error, calls, observed, lines = oracle
    assert 'compiler' not in row, (case, row)
    PROXY['CAPTURED']['agree'](row)
    events = row['ordinary']['entries']
    trace = row['ordinary']['metadata']
    assert all(r['before'] == r['after'] and r['events'] == 0 for r in trace), row
    assert len(calls) == len(events) == len(row['ordinary']['resumes']) == len(row['receipts']), (case, row)
    assert all(r[0] == 'a' for r in row['receipts']), row
    if not stock:
        PROXY['builder_missing'](row, error)
        assert not calls and not observed and not trace, row
        if case.startswith('pin:'):
            assert lines == [1], oracle
        return
    if case in ('scalar-root', 'inherited'):
        (probe,) = trace
        assert 'unsupportedClass' in probe['receiverFailure'] and not events, row
        assert 'unsupportedClass' in row['ordinary']['completion'] and 'unsupported' in row['seeded'], row
        assert (error is None) == (case == 'inherited'), oracle
        return
    if error is None:
        assert BASE['normal'](row), (case, row)
    elif type(error) is NameError:
        assert all(f'nameError "{error.name}"' in completion for completion in BASE['completions'](row)), row
    elif type(error) is AssertionError:
        assert all('assertionError' in completion for completion in BASE['completions'](row)), row
    elif type(error) is AttributeError:
        encoded = list(map(ord, str(error)))
        assert row['ordinary']['message'] == row['message'] == encoded, row
    else:
        raise AssertionError(oracle)
    resolved = [p for p in trace if 'names' in p]
    assert [{'tuple': p['names'], 'sameCall': p['code'] in events} for p in resolved] == observed, (case, row)
    assert all(len(p['names']) == len(p['captures']) for p in resolved), row
    if case in ('unbound', 'scalar-member', 'missing-member', 'after-method-shadow'):
        (probe,) = trace
        assert 'receiverFailure' in probe and not observed, row
    elif case in ('before-call', 'call-fault'):
        assert not trace and not observed, row
    else:
        assert len(trace) == len(observed), row
    if case == 'pin:7':
        assert lines == [1, 5, 7] and len(events) == 1
        assert observed == [{'tuple': ['__class__'], 'sameCall': True}] and len(row['heap']) == 5, row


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
    for prefix in prefixes[:2]:
        try:
            compile(prefix, PIN, 'exec')
        except IndentationError:
            pass
        else:
            raise AssertionError(prefix)
    sources = {f'pin:{n}': src.decode('ascii') for n, src in enumerate(prefixes[2:], 3)} | fixtures()
    jobs = [(f'{tag}/{mask}', mask, source) for tag, source in sources.items() for mask in spaces]
    oracle = {tag: cpython(source, spaces[mask]) for tag, mask, source in jobs}
    results = {tag: {'kind': type(fault).__name__ if fault else 'normal', 'message': str(fault) if fault else None,
                    'calls': len(calls), 'reads': reads, 'lines': reached}
               for tag, (fault, calls, reads, reached) in oracle.items()}
    rows = {}
    if not args.oracle_only:
        PROXY['CAPTURED']['model'].__globals__['LEAN'] = LEAN
        rows = PROXY['CAPTURED']['model'](jobs)
        for tag, mask, _ in jobs:
            verification(tag.split('/')[0], rows[tag], oracle[tag], mask.startswith('stock'))
        print('Prefixes 3–6 unchanged in behavior; prefix 7 adds four stock normals and three missing-builder faults')
        print('98 controls: reached unbound callable/code, empty vs lexical tuple, first faults and no metadata call')
    if args.output:
        args.output.write_text(json.dumps({'sha256': SHA, 'prefixes': [hashlib.sha256(p).hexdigest() for p in prefixes],
                                          'rows': rows, 'cpython': results}, indent=2) + '\n')


if __name__ == '__main__':
    main()
