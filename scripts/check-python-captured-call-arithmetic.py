#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check ordered returns through real captured nullary callback frames."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-immediate-lambda.py')))
FIXED = BASE['BASE']
PIN = 'tests/python/programs/original/k-python/programs/testdecorator.py'
DIGEST = '31d427c85ffb4bb9535c05a8c3d880257fa27f40a68cd09fe40671a533fa1012'
LEAN = BASE['LEAN'].replace('"x", "f"', '"x", "a", "b", "c", "f", "saved", "marker"').replace(
    '| .function fn => Json.mkObj [("code", toJson fn.code.key)]', '''| .function fn => Json.mkObj [
      ("code", toJson fn.code.key), ("cells", toJson (fn.captures.toArray.toList.map (·.address))),
      ("closure", toJson (fn.closureTuple.map (·.address)))]
  | .closureTupleData cells => Json.mkObj [("closureCells", toJson (cells.map (·.address)))]''')


def model(cases):
    gen = BASE['GEN']
    snippets = [gen['snippet'](i, tag, mask, source) for i, (tag, mask, source) in enumerate(cases)]
    return {key: value for i in range(0, len(snippets), 14) for key, value in
            gen['R']['run_batch'](FIXED['ROOT'], gen['R']['PREAMBLE'] + LEAN, snippets[i:i + 14]).items()}


def cpython(source, namespace):
    env = dict(namespace, __builtins__=dict(namespace['__builtins__']))
    code = compile(source, PIN, 'exec', dont_inherit=True, optimize=0)
    entries, returns = [], []
    fault = None

    def trace(frame, event, arg):
        if frame.f_code.co_filename == PIN and frame.f_code is not code:
            if event == 'call':
                entries.append(frame.f_code.co_name)
            elif event == 'return':
                returns.append(arg)
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except (TypeError, AssertionError, NameError) as err:
        fault = err
    finally:
        sys.settrace(None)
    return env, fault, entries, returns


def agree(row):
    assert row['ordinary'] == row['finite'], row
    assert row['ordinary']['heap'] == row['heap'] and row['ordinary']['globals'] == row['globals'], row


def controls():
    twice = 'def make():\n def first(): return 3\n return lambda: first() + first()\nsaved=make()\nassert saved() == 6\n'
    combine = 'def f():\n def first(): return 3\n def second(): return 5\n return (lambda: first() + second())()\nassert f() == 8\n'
    rebind = ('def f():\n def before(): return 1\n def after(): return 7\n second = before\n def first():\n'
              '  nonlocal second\n  second = after\n  return 3\n return (lambda: first() + second())()\nassert f() == 10\n')
    subtract = 'def f():\n def first(): return 3\n return (lambda: first() - 5)()\nassert f() == -2\n'
    writing = 'def second():\n  global marker\n  marker = 9\n  return 1'
    left = combine.replace('first(): return 3', 'first(): return missing').replace('def second(): return 5', writing)
    right = combine.replace('def first(): return 3', writing.replace('second()', 'first()').replace('return 1', 'return f'))
    right = right.replace('second(): return 5', 'second(): return missing')
    refused = combine.replace('first(): return 3', 'first(): return f').replace('def second(): return 5', writing)
    cases = {
        'escaped': (twice, ['make', '<lambda>', 'first', 'first'], [0, 2, 1, 1], [3, 3, 6]),
        'combine': (combine, ['f', '<lambda>', 'first', 'second'], [0, 3, 1, 2], [3, 5, 8, 8]),
        'rebind': (rebind, ['f', '<lambda>', 'first', 'after'], [0, 4, 3, 2], [3, 7, 10, 10]),
        'subtract': (subtract, ['f', '<lambda>', 'first'], [0, 2, 1], [3, -2, -2]),
        'left_failure': (left, ['f', '<lambda>', 'first'], [0, 3, 1], None),
        'right_failure': (right, ['f', '<lambda>', 'first', 'second'], [0, 3, 1, 2], None),
        'noninteger_refusal': (refused, ['f', '<lambda>', 'first', 'second'], [0, 3, 1, 2], None),
    }
    namespace = {'__builtins__': {}}
    rows = model((tag, 'true_empty', case[0]) for tag, case in cases.items())
    for tag, (source, calls, keys, results) in cases.items():
        env, fault, entries, returned = cpython(source, namespace)
        row = rows[tag]
        agree(row)
        assert entries == calls and row['ordinary']['entries'] == keys, (tag, row, entries)
        assert row['globals']['marker'] == env.get('marker'), row
        resumes = row['ordinary']['resumes']
        if results is not None:
            assert fault is None and row['ordinary']['completion'].endswith('.normal') and row['seeded'] == 'Except.ok ()', row
            assert resumes[-len(results):] == results, row
            assert len(resumes) == len(keys), row
            expected_returns = results if tag != 'escaped' else [env['saved'], *results]
            assert returned == expected_returns, (tag, returned)
            if tag == 'escaped':
                saved = row['globals']['saved']
                assert saved == {'code': 2, 'cells': [0], 'closure': 1}, row
                assert row['heap'][saved['closure']] == {'closureCells': saved['cells']}, row
                assert row['heap'][saved['cells'][0]]['code'] == 1, row
                assert env['saved'].__closure__[0].cell_contents.__name__ == 'first'
                assert [item[0] for item in row['receipts']] == ['make', 'saved'], row
                assert 'captures := #v[{ address := 0 }]' in row['receipts'][0][1], row
            else:
                assert len(row['receipts']) == 1 and row['receipts'][0][0] == 'f', row
        elif tag == 'noninteger_refusal':
            assert type(fault) is TypeError and env['marker'] == 9, (fault, env)
            assert resumes[-1] == 1 and not row['receipts'], row
            assert 'unsupportedAugmentedAssignment' in row['ordinary']['completion'] and 'directCallFault' in row['seeded'], row
        else:
            assert type(fault) is NameError and fault.name == 'missing', fault
            assert all('nameError "missing"' in view for view in (row['ordinary']['completion'], row['seeded'], resumes[-1])), row
            assert len(row['receipts']) == 1 and row['receipts'][0][0] == 'f' and 'Except.error' in row['receipts'][0][1], row
    print('Separate supplied controls: four normals, two delivered NameErrors, one post-call arithmetic model refusal')


def pinned(corpus, output, *, historical=False):
    raw = (corpus / PIN).read_bytes()
    physical = raw.splitlines(keepends=True)
    assert len(physical) == 12 and hashlib.sha256(raw).hexdigest() == DIGEST
    spaces, _ = FIXED['namespaces'](corpus)
    cases, hashes = [], {}
    for line in range(1, len(physical) + 1):
        prefix = b''.join(physical[:line])
        hashes[line] = hashlib.sha256(prefix).hexdigest()
        try:
            compile(prefix, PIN, 'exec', dont_inherit=True, optimize=0)
        except SyntaxError:
            assert line in (1, 4, 7, 8, 9), line
        else:
            cases.extend((f'{line}:{mask}', line, mask, prefix.decode('ascii')) for mask in spaces)
    rows = model((tag, mask, text) for tag, _, mask, text in cases)
    for tag, line, mask, text in cases:
        env, fault, entries, returned = cpython(text, spaces[mask])
        row = rows[tag]
        assert fault is None
        if line >= 10:
            assert entries[:2] == ['b', 'a'] and 'c' in env
            assert returned[1] is env['c'] and env['c'].__closure__[0].cell_contents is returned[0]
            assert returned[0].__closure__[0].cell_contents.__name__ == 'c'
            if line == 12:
                assert entries[2:] == ['<lambda>', '<lambda>', 'c', '<lambda>', 'c']
                assert returned[2:] == [5, 3, 5, 3, 6]
            if historical:
                assert 'compiler' in row and 'statementProfile' in row['compiler'], row
                continue
            agree(row)
            assert row['seeded'] == 'Except.ok ()' and row['ordinary']['completion'].endswith('.normal'), row
            keys = [2, 0, 1, 3, 4, 3, 4] if line == 12 else [2, 0]
            assert row['ordinary']['entries'] == keys, row
            resumes = row['ordinary']['resumes']
            assert len(resumes) == len(keys) and (line != 12 or resumes[2:] == returned[2:]), row
            offset = int(mask.startswith('stock'))
            outer = {'code': 1, 'cells': [offset + 2], 'closure': offset + 3}
            inner = {'code': 3, 'cells': [offset], 'closure': offset + 1}
            assert row['globals']['c'] == outer and row['heap'][offset:] == [
                {'code': 4, 'cells': [], 'closure': None}, {'closureCells': inner['cells']},
                inner, {'closureCells': outer['cells']}], row
            receipts = row['receipts']
            assert [entry[0] for entry in receipts] == (['b', 'a', 'c'] if line == 12 else ['b', 'a']), row
            assert f'address := {inner["closure"]}' in receipts[0][1], row
            assert f'address := {outer["closure"]}' in receipts[1][1], row
            assert line != 12 or receipts[2][1].endswith('.int 6)'), row
        else:
            agree(row)
            assert not entries and not returned and not row['ordinary']['entries'] and not row['ordinary']['resumes'], row
            assert not row['receipts'] and row['seeded'] == 'Except.ok ()' and row['ordinary']['completion'].endswith('.normal'), row
            assert len(row['heap']) == int(mask.startswith('stock')), row
            assert row['globals']['a']['code'] == 0 and row['globals']['c'] is None, row
            assert (row['globals']['b']['code'] == 2) if line >= 5 else row['globals']['b'] is None, row
    if output:
        output.write_text(json.dumps(dict(hashes=hashes, observations=rows), indent=2) + '\n')
    print('Exact pin: 28 definition-only normals; ' + (
        '21 decorated prefixes compiler-refused' if historical else '21 decorated prefix normals, including seven whole-file normals'))


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--historical', action='store_true', help='expect the #9017 frontier on a parent checkout')
    args = parser.parse_args()
    controls()
    if args.corpus:
        pinned(args.corpus, args.output, historical=args.historical)


if __name__ == '__main__':
    main()
