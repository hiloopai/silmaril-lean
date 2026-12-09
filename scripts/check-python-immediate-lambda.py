#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Replay the closed-scope immediate lambda assertion and its ordered failure paths."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-fixed-keyword-collector.py')))
GEN = BASE['GEN']
PIN = 'tests/python/programs/original/k-python/programs/testlambda.py'
DIGEST = '1f261da51291d2f44281706d3457d6b85d07b8d685e47c52f617e6c551262693'

# Keep the shared seven runner recipes and additionally project the real
# return at each caller resumption, not the later assertion completion.
LEAN = BASE['LEAN'].replace('(["f", "g",', '(["<lambda>", "x", "f", "g",').replace(
    '("entries", toJson entries),', '''("entries", toJson entries),
      ("resumes", toJson (events.filterMap fun
        | .resume (.ok (.int n)) => some (toJson n)
        | .resume (.ok value) => some (toJson (reprStr value))
        | .resume (.error error) => some (toJson (reprStr error))
        | _ => none)),''')


def model(cases):
    snippets = [GEN['snippet'](i, tag, mask, source) for i, (tag, mask, source) in enumerate(cases)]
    return GEN['R']['run_batch'](BASE['ROOT'], GEN['R']['PREAMBLE'] + LEAN, snippets)


def cpython(source, namespace):
    env = dict(namespace, __builtins__=dict(namespace['__builtins__']))
    code = compile(source, PIN, 'exec', dont_inherit=True, optimize=0)
    entries, returns = [], []
    fault = None

    def trace(frame, event, arg):
        if frame.f_code.co_filename == PIN and frame.f_code.co_name == '<lambda>':
            if event == 'call':
                entries.append(dict(frame.f_locals))
            elif event == 'return':
                returns.append(arg)
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except (TypeError, NameError, ZeroDivisionError, AssertionError) as error:
        fault = (type(error).__name__, getattr(error, 'name', None))
    finally:
        sys.settrace(None)
    return fault, env, entries, returns


def check(row, entries, returns, marker, error=None, captured=False):
    assert row['ordinary'] == row['finite'], row
    assert row['ordinary']['entries'] == entries and len(row['receipts']) == len(returns), row
    assert row['ordinary']['resumes'] == returns, row
    assert len(row['heap']) == int(captured) and row['ordinary']['heap'] == row['heap'], row
    for view in (row['globals'], row['ordinary']['globals']):
        assert view['result'] == marker and view['<lambda>'] is None, row
    for (callee, result), returned in zip(row['receipts'], returns):
        assert callee == '<lambda>', row
        if isinstance(returned, int):
            assert 'Except.ok' in result and re.search(r'Value\.int\s+' + str(returned) + r'\b', result), row
        else:
            assert 'Except.error' in result and 'nameError' in result, row
    if error:
        assert error in row['ordinary']['completion'] and error in row['seeded'], row
    else:
        assert row['ordinary']['completion'].endswith('.normal') and row['seeded'].startswith('Except.ok'), row


def controls():
    # Never share these short programs with the exact corpus replay.
    cases = {
        'lexical': ('x=14\nassert (lambda x: x * 2)(3) == 6\n', None, [0], [6], 2, None),
        'global': ('x=14\nassert (lambda y: y + x)(3) == 17\n', None, [0], [17], 2, None),
        'two_children': ('assert (lambda: 2)() == 2\nassert (lambda x, y: x + y)(5, 4) == 9\n',
                         None, [0, 1], [2, 9], 2, None),
        'next_child': ('assert (lambda: 2)() == 2\ndef f(v): return v\n',
                       None, [0], [2], 2, None),
        'mismatch': ('assert (lambda x: x + 1)(4) == 99\n', ('AssertionError', None), [0], [5], 1, 'assertionError'),
        'rhs_after_return': ('assert (lambda x: x + 1)(4) == missing\n',
                             ('NameError', 'missing'), [0], [5], 1, 'nameError "missing"'),
        'first_actual': ('assert (lambda x, y: x + absent)(first, second) == expected\n',
                         ('NameError', 'first'), [], [], 1, 'nameError "first"'),
        'second_actual_before_arity': ('assert (lambda: absent)(5, second) == expected\n',
                                       ('NameError', 'second'), [], [], 1, 'nameError "second"'),
        'arity_before_body_and_rhs': ('assert (lambda x: missing)() == expected\n',
                                      ('TypeError', None), [], [], 1, 'positionalArity 1 0'),
        'body_before_rhs': ('assert (lambda x: missing)(1) == expected\n',
                            ('NameError', 'missing'), [0], ['nameError "missing"'], 1, 'nameError "missing"'),
    }
    refused = {
        'default': 'assert (lambda x=2: x)() == 2\n',
        'keyword': 'assert (lambda x: x)(x=2) == 2\n',
        'message': 'assert (lambda x: x)(2) == 2, missing\n',
        'callback': 'assert (lambda x: f(x))(2) == 2\n',
    }
    sources = {tag: 'result=1\n' + case[0] + 'result=2\n' for tag, case in cases.items()} | refused
    rows = model([(tag, 'true_empty', text) for tag, text in sources.items()])
    for tag, (_, fault, entries, returns, marker, lean_error) in cases.items():
        observed, env, frames, values = cpython(sources[tag], {'__builtins__': {}})
        assert observed == fault and env['result'] == marker and len(frames) == len(entries), tag
        if tag == 'body_before_rhs':
            assert values == [None], tag
            result = rows[tag]['ordinary']['resumes']
            assert len(result) == 1 and returns[0] in result[0], (tag, result)
            returns = result
        else:
            assert values == returns, (tag, values)
        check(rows[tag], entries, returns, marker, lean_error)
    assert rows['next_child']['globals']['f'] == {'code': 1}
    for tag in refused:
        assert 'compiler' in rows[tag], (tag, rows[tag])
    print(f'{len(cases)} supplied admissions (four normal, six typed faults), {len(refused)} compiler refusals')


def namespace_controls(spaces):
    read = 'result=1\nassert (lambda: 5)() == __name__\nresult=2\n'
    shadow = '__name__=4\nassert (lambda x: x + __name__)(1) == 5\nresult=2\n'
    rows = model([(f'{probe}:{mask}', mask, source) for mask in spaces
                  for probe, source in (('read', read), ('shadow', shadow))])
    for mask, space in spaces.items():
        captured = mask.startswith('stock')
        fault, env, entries, returns = cpython(read, space)
        expected = ('AssertionError', None) if captured else ('NameError', '__name__')
        assert (fault, env['result'], entries, returns) == (expected, 1, [{}], [5]), mask
        check(rows['read:' + mask], [0], [5], 1,
              'assertionError' if captured else 'nameError "__name__"', captured)
        fault, env, entries, returns = cpython(shadow, space)
        assert (fault, env['result'], entries, returns) == (None, 2, [{'x': 1}], [5]), mask
        check(rows['shadow:' + mask], [0], [5], 2, captured=captured)
    print('14 separate namespace controls: seven normals, four assertion faults, three name faults')


def pinned(corpus, output):
    raw = (corpus / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST and len(raw.splitlines(keepends=True)) == 1
    spaces, _ = BASE['namespaces'](corpus)
    rows = model([(mask, mask, raw.decode('ascii')) for mask in spaces])
    for mask, space in spaces.items():
        fault, env, entries, returns = cpython(raw, space)
        assert fault is None and entries == [{'x': 5}] and returns == [6] and env.keys() == space.keys()
        check(rows[mask], [0], [6], None, captured=mask.startswith('stock'))
    if output:
        output.write_text(json.dumps(dict(sha256=DIGEST, observations=rows), indent=2) + '\n')
    print('exact pin: seven normal completions per runner, seven real entries and returns, seven Seeded receipts')
    namespace_controls(spaces)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    controls()
    if args.corpus:
        pinned(args.corpus, args.output)


if __name__ == '__main__':
    main()
