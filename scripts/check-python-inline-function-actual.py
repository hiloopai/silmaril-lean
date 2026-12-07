#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check a fresh inline function through real linked argument and result slots."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys
from types import FunctionType

ATTR = runpy.run_path(str(Path(__file__).with_name('check-python-function-attributes.py')))
MODEL = ATTR['PROXY']['CAPTURED']
PIN = 'original/lambda-py/python-reference/functions/func_attr2.py'
SHA = '2156e3ad95690ec2720cdd2872edb18b0f79dfed17937de1a1e0ecbcd02774bb'
LEAN = ATTR['LEAN'].replace(
    '| .resume (.ok value) => some (toJson (reprStr value))',
    '| .resume (.ok value) => some (describe session.heap value)').replace(
    'private def observe (tag mask', '''private def viewActuals {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable) :
    Nat → State scope → List Json
  | 0, _ => []
  | fuel + 1, source =>
    let (events, reached) := advance table source
    let arguments := events.filterMap fun
      | .enter (.function fn) => match reached with
        | .calling invocation _ => match invocation.state with
          | .running heap frame .. =>
            let locals := (List.finRange _).filterMap fun i => do
              let .ok (.function actual) := frame.read heap (.local i) | none
              let some slot := actual.attributeSlot | none
              return Json.mkObj [("value", describe heap (.function actual)), ("contents", toJson
                ((heap.dictionaryEntries? ⟨slot.address⟩).map fun entries =>
                  entries.map fun (key, value) => [atom key, atom value]))]
            some (Json.mkObj [("callee", toJson fn.code.key), ("functionSlots", toJson locals)])
          | _ => none
        | _ => none
      | _ => none
    match reached with
    | .finished .. => arguments
    | _ => arguments ++ viewActuals table fuel reached

private def observe (tag mask''').replace(
    '("finite", view (runPrefixFinite rows 512 start)),',
    '("finite", view (runPrefixFinite rows 512 start)), ("actuals", toJson (viewActuals compiled.table 512 start)),')

CALL = '___assertEqual(f(lambda: None).x, 22)\n'
DEF = 'def f(g):\n g.x = 22\n return g\n'
CONTROLS = {
    'alias': ('def f(g):\n alias = g\n alias.x = 22\n return g\n' + CALL),
    'two-evaluations': DEF + CALL + CALL,
    'return-other': ('def other(): return 0\nother.x = 22\n'
                     'def f(g):\n g.x = 7\n return other\n' + CALL),
    'uninvoked-body': DEF + CALL.replace('lambda: None', 'lambda: missing'),
    'invoked-body': ('def f(g):\n n = g()\n g.x = n\n return g\n' + CALL.replace('lambda: None', 'lambda: 22')),
    'missing-read': 'def f(g): return g\n' + CALL,
    'inner-missing': DEF + 'del f\n' + CALL,
    'inner-shadow': DEF + 'f = 0\n' + CALL,
    'outer-shadow': DEF + '___assertEqual = 0\n' + CALL,
    'arity': 'def f(g, extra): return g\n' + CALL,
    'helper-saved': ('def f(g):\n global ___assertEqual\n ___assertEqual = 0\n g.x = 22\n return g\n' + CALL),
    'inner-rebound': DEF + 'def other(g):\n g.x = 22\n return g\nf = other\n' + CALL,
    'rhs-fault': 'def f(g):\n g.x = missing\n return g\n' + CALL,
    'reserved': DEF + CALL.replace(').x', ').__code__'),
}


def oracle(source, label, supplied):
    env = dict(supplied, __builtins__=dict(supplied['__builtins__']))
    code = compile(source, label, 'exec', dont_inherit=True)
    held, entries, returns = [], [], []

    def describe(value):
        if not isinstance(value, FunctionType):
            return value
        ident = next((i for i, obj in enumerate(held) if obj is value), len(held))
        if ident == len(held):
            held.append(value)
        return dict(identity=ident, name=value.__code__.co_name, fields=dict(vars(value)))

    def trace(frame, event, value):
        if frame.f_code.co_filename == label and frame.f_code is not code:
            if event == 'call':
                entries.append([frame.f_code.co_name, describe(frame.f_locals.get('g'))])
            elif event == 'return':
                returns.append(describe(value))
        return trace

    error = None
    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as caught:
        error = caught
    finally:
        sys.settrace(None)
    return {'error': type(error).__name__ if error else None, 'name': getattr(error, 'name', None),
            'entries': entries, 'returns': returns, 'objects': [describe(obj) for obj in held],
            'outerRebound': env.get('___assertEqual') == 0}


def verify(tag, row, expected):
    case, mask = tag.split('/')
    if case == 'reserved':
        assert 'expressionProfile' in row['compiler'], (tag, row)
        return
    assert 'compiler' not in row, (tag, row)
    MODEL['agree'](row)
    assert expected['error'] is not None or ATTR['BASE']['normal'](row), (tag, row)
    if expected['error'] == 'NameError':
        assert all(f'nameError "{expected["name"]}"' in value for value in ATTR['BASE']['completions'](row)), (tag, row)
    elif expected['error'] == 'AttributeError':
        assert all('attributeError' in value for value in ATTR['BASE']['completions'](row)), (tag, row)
    elif expected['error'] == 'TypeError':
        fault = 'notCallable' if case != 'arity' else 'positionalArity 2 1'
        assert all(fault in value for value in ATTR['BASE']['completions'](row)), (tag, row)
    elif expected['error'] is not None:
        raise AssertionError((tag, expected))
    enters = row['ordinary']['entries']
    assert len(enters) == len(expected['entries']) == len(row['actuals']), (tag, row)
    assert enters == [entry['callee'] for entry in row['actuals']], (tag, row)
    if not enters:
        assert not row['ordinary']['resumes'] and not row['receipts'], (tag, row)
        owned = 2 if case == 'return-other' else 0
        if (case == 'arity' and expected['error'] == 'TypeError') or (
                case == 'inner-shadow' and expected['error'] == 'TypeError'):
            owned += 1  # argument evaluated before call preparation/binding fails
        assert sum(isinstance(cell, list) for cell in row['heap']) == owned, (tag, row)
    mapping = {}
    for (_, actual), reached in zip(expected['entries'], row['actuals'], strict=True):
        if actual is None:
            assert not reached['functionSlots'], (tag, row)
            continue
        (g,) = reached['functionSlots']
        assert g['contents'] == [] and g['value']['attributes'] is not None, (tag, row)
        mapping[actual['identity']] = g['value']
    for at, expected_value in zip(row['ordinary']['resumes'], expected['returns'], strict=True):
        if isinstance(expected_value, dict):
            bound = mapping.setdefault(expected_value['identity'], at)
            assert at == bound and isinstance(at, dict), (tag, row)
        elif isinstance(expected_value, int):
            assert at == expected_value, (tag, row)
    slots = [value['attributes'] for value in mapping.values()]
    assert len(set(slots)) == len(slots), (tag, row)
    for value in expected['objects']:
        assert dict(row['heap'][mapping[value['identity']]['attributes']]) == value['fields'], (tag, row)
    if expected['outerRebound'] and expected['entries']:
        assert row['globals']['___assertEqual'] == 0, (tag, row)
    successful_inner = [callee for callee, actual in expected['entries'] if actual is not None]
    receipts = [name for name, _ in row['receipts']]
    if expected['error'] is None:
        assert receipts == [name for _ in successful_inner for name in ('f', '___assertEqual')], (tag, row)
    elif enters:
        assert receipts == (['f', '___assertEqual'] if case == 'outer-shadow' else ['f']), (tag, row)
        if case == 'rhs-fault':
            assert 'nameError "missing"' in row['receipts'][0][1], (tag, row)
    if case in ('prefix:5', 'prefix:6'):
        helper = mask in ('legacy_builtin', 'legacy_preamble', 'stock_preamble', 'stock_helpers_preamble')
        if helper:
            assert expected['entries'] == [['f', {'identity': 0, 'name': '<lambda>', 'fields': {}}]], (tag, expected)
            assert expected['returns'] == [{'identity': 0, 'name': '<lambda>', 'fields': {'x': 22}}], (tag, expected)
            assert len(enters) == 1 and mapping[0]['code'] != enters[0], (tag, row)
            assert 'address := ' + str(slots[0]) in row['receipts'][0][1], (tag, row)
        else:
            assert expected['name'] == '___assertEqual' and not enters and not mapping, (tag, row)
    if case == 'return-other' and enters:
        assert slots[0] != slots[1] and row['ordinary']['resumes'] == [mapping[1]], (tag, row)
    if case == 'inner-rebound' and enters:
        assert expected['entries'][0][0] == 'other' and enters == [row['globals']['f']['code']], (tag, row)
    if case == 'invoked-body' and enters:
        assert enters[-1] == mapping[0]['code'] and row['ordinary']['resumes'][0] == 22, (tag, row)
    if case == 'two-evaluations' and enters:
        assert len(slots) == 2 and slots[0] < slots[1], (tag, row)


def main():
    assert sys.version_info[:3] == (3, 13, 5) and sys.implementation.name == 'cpython'
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == SHA
    lines = raw.splitlines(keepends=True)
    try:
        compile(lines[0], PIN, 'exec', dont_inherit=True)
    except IndentationError:
        pass
    else:
        raise AssertionError('physical prefix 1 is incomplete')
    prefixes = {f'prefix:{n}': b''.join(lines[:n]).decode('ascii') for n in range(1, len(lines)+1)}
    sources = {k: v for k, v in prefixes.items() if k != 'prefix:1'} | CONTROLS
    spaces, _ = MODEL['FIXED']['namespaces'](args.corpus)
    jobs = [(f'{case}/{mask}', mask, source) for case, source in sources.items() for mask in spaces]
    expected = {key: oracle(source, key, spaces[mask]) for key, mask, source in jobs}
    MODEL['model'].__globals__['LEAN'] = LEAN.replace('"actual", "alias"', '"actual", "alias", "___assertEqual"')
    rows = MODEL['model'](jobs)
    if args.output:
        args.output.write_text(json.dumps({'prefixes': {k: hashlib.sha256(v.encode('ascii')).hexdigest()
                                                        for k, v in prefixes.items()},
                                          'rows': rows, 'cpython': expected}, indent=2)+'\n')
    for key, _, _ in jobs:
        verify(key, rows[key], expected[key])
    print('Physical prefixes 5–6 admit 8 normal completions and 6 missing-helper faults; no lambda invoked on pin')
    print(f'{len(CONTROLS)*len(spaces)} controls across the unchanged seven recipes')


if __name__ == '__main__':
    main()
