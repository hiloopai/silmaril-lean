#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay checked own-instance membership after actual constructor settlement."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

OWN = runpy.run_path(str(Path(__file__).with_name('check-python-class-own-membership.py')))
PROXY = OWN['PROXY']
PIN = OWN['PIN']
CHECK = r'''
private def activeInvocation {scope : Source.Scope} : State scope → Option Core.Closure.Executor.State
  | .calling invocation _ | .callingFinite invocation _ _ | .callingAssertion invocation _ _
  | .callingAssertionFinite invocation _ _ _ => some invocation.state
  | _ => none
private def instanceView (heap : Core.Closure.Heap) (value : Core.Closure.LinkedInstance) : Json :=
  let dictionary := match Core.Closure.Class.instanceParts heap value with
    | .ok (_, some object, items) => Json.mkObj [("id", toJson object.address),
        ("items", toJson (items.map fun (key, value) => [atom key, atom value]))]
    | _ => Json.null
  Json.mkObj [("id", toJson value.identity.address), ("class", toJson value.classId.address), ("dict", dictionary)]
private def terminalHeap {scope : Source.Scope} : State scope → Core.Closure.Heap
  | .ready session _ | .finished session _ => session.heap
  | _ => .empty
private def traced {scope : Source.Scope} (step : State scope → List Core.Closure.Executor.Event × State scope) :
    Nat → State scope → Option Core.Closure.LinkedInstance → Bool →
    List Core.Closure.Executor.Event × State scope × List Json
  | 0, state, _, _ => ([], state, [])
  | _+1, state@(.finished ..), _, _ => ([], state, [])
  | fuel+1, state, receiver, sealed =>
    let (events, next) := step state
    let (saved, observation) := if sealed then (receiver, []) else match events, activeInvocation next with
      | [.enter (.function fn)], some (.running heap (layout := layout) frame _ _) =>
        if inBounds : 0 < layout.locals then
          match frame.locals ⟨0, inBounds⟩ with
          | some (.linkedInstance self) => (some self, [Json.mkObj [("phase", toJson ("entry" : String)),
              ("code", toJson fn.code.key), ("self", instanceView heap self)]])
          | _ => (receiver, [])
        else (receiver, [])
      | [.resume result], some (.receiving heap _ _ _) =>
        let result := match result with
          | .ok .none => Json.null
          | _ => toJson (reprStr result)
        (receiver, [Json.mkObj [("phase", toJson ("resume" : String)), ("value", result),
          ("self", receiver.elim Json.null (instanceView heap))]])
      | [.complete (.ok (.linkedInstance returned))], _ =>
        (receiver, [Json.mkObj [("phase", toJson ("constructor-return" : String)),
          ("self", instanceView (terminalHeap next) returned)]])
      | _, _ => (receiver, [])
    let settled := events.any fun | .complete (.ok (.linkedInstance _)) => true | _ => false
    let (tail, final, snapshots) := traced step fuel next saved (sealed || settled)
    (events ++ tail, final, observation ++ snapshots)
private def traceView {scope : Source.Scope} : List Core.Closure.Executor.Event × State scope × List Json → Json
  | (events, state, snapshots) =>
    match view (events, state) with
    | output@(.obj _) => output.setObjVal! "trace" (toJson snapshots)
    | status => status
'''
LEAN = OWN['LEAN'].replace('"C", "Parent", "Child", "Meta"', '"C", "Parent", "Child", "Meta", "instance", "side"').replace(
    'private def observe (tag mask', CHECK + '\nprivate def observe (tag mask').replace(
    'view (runPrefix compiled.table 512 start)', 'traceView (traced (advance compiled.table) 512 start none false)').replace(
    'view (runPrefixFinite rows 512 start)', 'traceView (traced (advanceFinite rows) 512 start none false)')


def model(jobs):
    PROXY['CAPTURED']['model'].__globals__['LEAN'] = LEAN
    return PROXY['CAPTURED']['model'](jobs)


def python_run(source, initial, supplied=False):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    if supplied:
        env['type'] = type
    code = compile(source, PIN, 'exec', dont_inherit=True)
    self_refs, frames, errors = [], [], set()

    def trace(frame, event, value):
        if frame.f_code.co_filename == PIN and frame.f_code.co_name == '__init__':
            receiver = frame.f_locals['self']
            if event == 'call':
                self_refs.append(receiver)
                frames.append(('entry', dict(vars(receiver))))
            elif event == 'exception':
                errors.add(id(frame))
            elif event == 'return':
                assert receiver is self_refs[-1]
                assert type(receiver) is env.get('C')
                frames.append(('fault' if id(frame) in errors else 'return', value, dict(vars(receiver))))
        return trace

    fault = None
    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as error:
        fault = error
    finally:
        sys.settrace(None)
    return env, fault, self_refs, frames


def common(row):
    assert 'compiler' not in row, row
    PROXY['CAPTURED']['agree'](row)
    return row['ordinary']['trace']


def finished_constructor(row, expected, later_call=False):
    entry, resume, returned = common(row)
    assert [entry['phase'], resume['phase'], returned['phase']] == ['entry', 'resume', 'constructor-return'], row
    assert entry['self']['dict']['items'] == [] and resume['value'] is None, row
    assert resume['self'] == returned['self'], row
    assert (entry['self']['id'], entry['self']['dict']['id']) == (returned['self']['id'], returned['self']['dict']['id']), row
    assert dict(returned['self']['dict']['items']) == expected, row
    entries = row['ordinary']['entries']
    assert returned['self']['class'] == row['globals']['C']['class'] and entries[0] == entry['code'], row
    assert len(entries) == 1 + later_call, row
    if later_call:
        assert entries[1] == row['globals']['f']['code']
        assert 'linkedInstance' in row['ordinary']['resumes'][-1], row
    return returned['self']


def physical(raw, spaces):
    lines = raw.splitlines(keepends=True)
    prefixes = [b''.join(lines[:n]) for n in range(1, len(lines) + 1)]
    jobs = [(f'{n}:{mask}', mask, prefix.decode('ascii'))
            for n, prefix in enumerate(prefixes[6:], 7) for mask in spaces]
    rows = model(jobs)
    for tag, mask, source in jobs:
        row = rows[tag]
        env, fault, objects, frames = python_run(source, spaces[mask])
        if mask.startswith('stock'):
            assert fault is None and type(objects[0]) is env['C'] and len(objects) == 1
            assert frames == [('entry', {}), ('return', None, {'a': 1})]
            obj = finished_constructor(row, {'a': 1})
            assert OWN['BASE']['normal'](row) and len(row['heap']) == 4, row
            assert row['heap'][obj['dict']['id']] == [['a', 1]], row
            assert len(row['receipts']) == 1 and row['receipts'][0][0] == 'C' and 'linkedInstance' in row['receipts'][0][1], row
        else:
            assert not objects and not common(row) and not row['receipts'] and not row['ordinary']['entries'], row
            PROXY['builder_missing'](row, fault)
    print('Physical prefixes 7–8: 14 admissions, eight normals and six missing-builder faults')
    return {'hashes': [hashlib.sha256(prefix).hexdigest() for prefix in prefixes], 'rows': rows}


BASE_CLASS = 'class C:\n def __init__(self):\n  self.a = 1\nmarker = 4\n'
CASES = {
    'missing': BASE_CLASS + 'assert "missing" in C().__dict__, "lost: Ω"\nmarker = 99\n',
    'negative': BASE_CLASS + 'assert "a" not in C().__dict__, ""\nmarker = 99\n',
    'inherited': BASE_CLASS.replace('class C:\n', 'class C:\n inherited = 2\n') +
                 'assert "inherited" not in C().__dict__, "unreached"\nmarker = 5\n',
    'base': 'class Parent:\n inherited = 2\nclass C(Parent): pass\nmarker = 4\n'
            'assert "inherited" not in C().__dict__, "unreached"\nmarker = 5\n',
    'alias': BASE_CLASS + 'instance = C()\nalias = instance\nassert "later" not in alias.__dict__\n'
             'f = lambda x: x\nf(instance).later = 7\nassert "later" in alias.__dict__, "unreached"\nmarker = 5\n',
    'failed-init': 'marker = 4\nclass C:\n def __init__(self):\n  global marker\n  marker = 8\n'
                   '  self.a = 1\n  assert False\nassert "missing" in C().__dict__, "not reached"\nmarker = 99\n',
    'invalid-return': 'marker = 4\nclass C:\n def __init__(self):\n  global marker\n  marker = 8\n'
                      '  self.a = 1\n  return 3\nassert "missing" in C().__dict__, "not reached"\nmarker = 99\n',
    'arity': 'class C:\n def __init__(self, extra): self.a = extra\nmarker = 4\n'
             'assert "a" in C().__dict__, "not reached"\nmarker = 99\n',
    'unbound': 'marker = 4\nassert "a" in C().__dict__, "not reached"\nmarker = 99\n',
    'nonclass': 'marker = 4\nC = 7\nassert "a" in C().__dict__, "not reached"\nmarker = 99\n',
    'meta': 'class Meta(type): pass\nclass C(metaclass=Meta): pass\nmarker = 4\n'
            'assert "a" not in C().__dict__\nmarker = 5\n',
    'descriptor': 'class C:\n def __getattribute__(self, name): return 7\n'
                  'marker = 4\nassert "a" in C().__dict__\nmarker = 99\n',
}


def controls(spaces):
    jobs = [(f'{"supplied" if name == "meta" else "control"}:{name}:{mask}', mask, source)
            for name, source in CASES.items() for mask in spaces]
    rows = model(jobs)
    for tag, mask, source in jobs:
        _, name, _ = tag.split(':')
        row = rows[tag]
        env, fault, objects, frames = python_run(source, spaces[mask], supplied=(name == 'meta'))
        if name == 'descriptor':
            assert 'moduleClassProfile "C"' in row['compiler'], row
            assert type(fault) is (TypeError if mask.startswith('stock') else NameError)
            continue
        trace = common(row)
        if not mask.startswith('stock') and name not in ('unbound', 'nonclass'):
            assert not objects and not trace and not row['receipts'], row
            # A reached scalar marker can precede builder failure, without allocating.
            PROXY['builder_missing'](row, fault)
            continue
        if name in ('arity', 'unbound', 'nonclass', 'meta'):
            assert not trace and not row['receipts'] and not row['ordinary']['entries'], row
            if name == 'arity':
                assert type(fault) is TypeError and not frames and not objects
                assert all('positionalArity 2 1' in status for status in OWN['BASE']['completions'](row)), row
                assert len(row['heap']) == 4 and row['heap'][-1] == [], row
            elif name == 'unbound':
                assert type(fault) is NameError and fault.name == 'C'
                assert all('nameError "C"' in status for status in OWN['BASE']['completions'](row)), row
            else:
                assert (fault is None) == (name == 'meta')
                assert 'unsupported' in row['ordinary']['completion'] and 'unsupported' in row['seeded'], row
            assert row['globals']['marker'] == 4, row
            continue
        if name in ('failed-init', 'invalid-return'):
            assert len(objects) == 1 and frames[0] == ('entry', {}) and frames[-1][-1] == {'a': 1}
            assert type(fault) is (AssertionError if name == 'failed-init' else TypeError)
            assert [step['phase'] for step in trace] == ['entry', 'resume'], row
            entered, resumed = trace[0]['self'], trace[-1]['self']
            assert entered['dict']['items'] == [] and resumed['dict']['items'] == [['a', 1]], row
            assert (entered['id'], entered['dict']['id']) == (resumed['id'], resumed['dict']['id']), row
            assert row['heap'][resumed['dict']['id']] == [['a', 1]] and row['globals']['marker'] == env['marker'] == 8, row
            assert row['message'] is row['ordinary']['message'] is None, row
            assert len(row['receipts']) == 1 and 'Except.error' in row['receipts'][0][1], row
            needle = 'assertionError' if name == 'failed-init' else 'typeError'
            assert all(needle in status for status in OWN['BASE']['completions'](row)), row
            continue
        if name == 'base':
            assert not objects and fault is None and env['C'].inherited == 2 and env['marker'] == 5
            assert OWN['BASE']['normal'](row) and row['globals']['marker'] == 5, row
            assert len(trace) == 1 and trace[0]['phase'] == 'constructor-return' and trace[0]['self']['dict']['items'] == [], row
            assert not row['ordinary']['entries'], row
            continue
        obj = finished_constructor(row, {'a': 1}, later_call=(name == 'alias'))
        assert [callee for callee, _ in row['receipts']] == (['C', 'f'] if name == 'alias' else ['C']), row
        assert all('linkedInstance' in result for _, result in row['receipts']), row
        assert len(objects) == 1 and frames == [('entry', {}), ('return', None, {'a': 1})]
        if name in ('missing', 'negative'):
            msg = 'lost: Ω' if name == 'missing' else ''
            assert type(fault) is AssertionError and fault.args == (msg,)
            assert row['message'] == row['ordinary']['message'] == list(map(ord, msg)) and row['globals']['marker'] == 4, row
        else:
            assert fault is None and OWN['BASE']['normal'](row) and env['marker'] == row['globals']['marker'] == 5, row
            if name == 'alias':
                assert objects[0] is env['instance'] is env['alias'] and vars(objects[0]) == {'a': 1, 'later': 7}
                assert row['globals']['instance'] == row['globals']['alias'] == {'instance': obj['id'], 'class': obj['class'], 'live': True}, row
                assert dict(row['heap'][obj['dict']['id']]) == {'a': 1, 'later': 7}, row
    print('84 explicit constructor and own-instance controls: identity, failure, return order, aliases and guarded refusals')
    return rows


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    raw = (args.corpus / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == OWN['SHA'] and len(raw.splitlines()) == 8
    spaces, _ = PROXY['CAPTURED']['FIXED']['namespaces'](args.corpus)
    data = {'physical': physical(raw, spaces), 'controls': controls(spaces)}
    if args.output:
        args.output.write_text(json.dumps(data, indent=2) + '\n')


if __name__ == '__main__':
    main()
