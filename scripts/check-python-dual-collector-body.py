#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare linked collector body assertions with CPython 3.13.5."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-immediate-lambda.py')))
FIXED = BASE['BASE']
PIN = 'tests/python/programs/original/k-python/programs/testfunctions12.py'
DIGEST = 'bd38f2719a6f544c4fb516d912f0b4fab9766444a22ae602d9034f3be37159e8'
LEAN = BASE['LEAN'].replace('"x", "f"', '"x", "a", "f"')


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
        if frame.f_code.co_filename == PIN and frame.f_code.co_name == 'a':
            if event == 'call':
                entries.append(dict(frame.f_locals))
            elif event == 'return':
                returns.append(arg)
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except (AssertionError, TypeError, NameError) as err:
        fault = err
    finally:
        sys.settrace(None)
    return env, fault, entries, returns


def check(row, entry_count, error=None):
    assert row['ordinary'] == row['finite'] and row['ordinary']['heap'] == row['heap'], row
    assert row['ordinary']['entries'] == [0] * entry_count, row
    assert [callee for callee, _ in row['receipts']] == ['a'] * entry_count, row
    assert len(row['ordinary']['resumes']) == entry_count, row
    if error:
        assert error in row['ordinary']['completion'] and error in row['seeded'], row
    else:
        assert row['ordinary']['completion'].endswith('.normal') and row['seeded'].startswith('Except.ok'), row


def controls():
    definition = 'def a(*tail, **extra):\n'
    nonempty = '    assert tail == (1, 2)\n    assert extra == {"y": 4, "x": 3}\n'
    empty = '    assert tail == ()\n    assert extra == {}\n'
    cases = {
        'nonempty': (nonempty, 'a(1, 2, x=3, y=4)', None),
        'empty_twice': (empty, 'a() is None\nassert a()', None),
        'first_assertion': (empty, 'a(1)', AssertionError),
        'second_assertion': (empty, 'a(x=3)', AssertionError),
        'unequal_return': ('    return 7\n', 'a()', AssertionError),
        'actual_before_body': (empty, 'a(missing, **{absent: 1})', NameError),
        'duplicate_before_later': (empty, 'a(x=1, **{"x": 2}, **missing)', TypeError),
        'bad_keyword_before_entry': (empty, 'a(**{1: 2})', TypeError),
    }
    refused = {
        'callback': definition + '    assert tail == make()\nassert a() is None\n',
        'reassignment': definition + '    extra = {}\n    assert extra == {}\nassert a() is None\n',
        'message': definition + '    assert extra == {}, absent\nassert a() is None\n',
    }
    sources = {key: definition + body + 'result = 1\nassert ' + call + ' is None\nresult = 2\n'
               for key, (body, call, _) in cases.items()}
    rows = model([(key, 'true_empty', text) for key, text in (sources | refused).items()])
    for tag, (_, _, error) in cases.items():
        row = rows[tag]
        env, fault, entries, returns = cpython(sources[tag], {'__builtins__': {}})
        assert (type(fault) if fault is not None else None) is error, (tag, fault)
        marker = 1 if error else 2
        assert row['globals']['result'] == env['result'] == marker, row
        if error is TypeError:
            check(row, 0, 'ExceptionClass.typeError')
            FIXED['match_type_error'](row, fault)
        elif error is NameError:
            assert fault.name == 'missing'
            check(row, 0, 'nameError "missing"')
        else:
            check(row, len(entries), 'assertionError' if error else None)
            assert not fault or not fault.args
        if tag == 'nonempty':
            assert entries == [{'tail': (1, 2), 'extra': {'x': 3, 'y': 4}}] and returns == [None]
            assert [list(entries[0]['extra']), row['heap'][1:]] == [['x', 'y'], [[['x', 3], ['y', 4]], [['y', 4], ['x', 3]]]], row
        elif tag == 'empty_twice':
            assert [entry['tail'] for entry in entries] == [(), ()] and entries[0]['tail'] is entries[1]['tail']
            assert entries[0]['extra'] is not entries[1]['extra'] and row['heap'] == [[], [], [], []], row
        elif tag == 'unequal_return':
            assert returns == [7] and row['ordinary']['resumes'] == [7], row
            assert 'Except.ok' in row['receipts'][0][1] and 'Value.int 7' in row['receipts'][0][1], row
        elif tag in ('first_assertion', 'second_assertion'):
            assert 'Except.error' in row['receipts'][0][1] and 'assertionError' in row['ordinary']['resumes'][0], row
            assert len(row['heap']) == 2, row
        elif tag == 'duplicate_before_later':
            assert row['heap'] == [[['x', 2]]], row
        elif tag == 'bad_keyword_before_entry':
            assert row['heap'] == [[[1, 2]]], row
        else:
            assert row['heap'] == [], row
    for key in refused:
        assert 'compiler' in rows[key], (key, rows[key])
    print('Separate controls: two normals, six delivered faults, three compiler refusals')


def pinned(corpus, output):
    raw = (corpus / PIN).read_bytes()
    physical = raw.splitlines(keepends=True)
    assert len(physical) == 5 and hashlib.sha256(raw).hexdigest() == DIGEST
    spaces, _ = FIXED['namespaces'](corpus)
    cases, hashes = [], {}
    for line in range(1, len(physical) + 1):
        prefix = b''.join(physical[:line])
        hashes[line] = hashlib.sha256(prefix).hexdigest()
        try:
            compile(prefix, PIN, 'exec', dont_inherit=True, optimize=0)
        except SyntaxError as err:
            assert (line, type(err)) == (1, IndentationError)
            continue
        cases.extend((f'{line}:{mask}', mask, prefix.decode('ascii')) for mask in spaces)
    rows = model(cases)
    for tag, mask, source in cases:
        env, fault, entries, returns = cpython(source, spaces[mask])
        whole = tag.startswith('5:')
        expected = ([{'x': (), 'y': {}}], [None]) if whole else ([], [])
        assert fault is None and (entries, returns) == expected, (tag, fault, entries, returns)
        row = rows[tag]
        check(row, int(whole))
        assert set(env) - set(spaces[mask]) == {'a'} and row['globals']['a'] == {'code': 0}, row
        assert len(row['heap']) == int(mask.startswith('stock')) + 2 * whole, row
        if whole:
            assert row['heap'][-2:] == [[], []], row
            assert row['ordinary']['resumes'][0].endswith('.none') and 'Except.ok' in row['receipts'][0][1], row
    if output:
        output.write_text(json.dumps(dict(hashes=hashes, observations=rows), indent=2) + '\n')
    print('Exact pin: 28 admitted normals per runner, including seven whole; seven real entries and returns')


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
