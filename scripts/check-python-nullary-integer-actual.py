#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare a bounded integer continuation after a real module call."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-captured-call-arithmetic.py')))
PIN = 'tests/python/programs/original/lambda-py/python-reference/types/test-add-with-funcs.py'
SHA = 'f81707aafaac1395bd7b1e2df5f7d8997a324974ca2a06e72c6c77b91044ff6c'
HELPER = '___assertEqual'
HEAD = 'x=0\ndef f():\n global x\n x=7\n return x\n'

CONTROLS = {
    'nonzero': (HEAD + '___assertEqual(f()+5+-2, 10)\n', 7, 1, ['f', HELPER], None),
    'save_outer': ('x=0\ndef f():\n global x, ___assertEqual\n x=7\n ___assertEqual=0\n return x\n'
                   '___assertEqual(f()+3, 10)\nassert ___assertEqual == 0\n', 7, 1, ['f', HELPER], None),
    'outer_fault': (HEAD + 'missing(f()+3, 10)\n', 0, 0, [], 'nameError "missing"'),
    'inner_missing': (HEAD + '___assertEqual(absent()+3, 10)\n', 0, 0, [], 'nameError "absent"'),
    'inner_fault': (HEAD.replace('return x', 'return absent') + '___assertEqual(f()+3, later)\n',
                    7, 1, ['f'], 'nameError "absent"'),
    'later_fault': (HEAD + '___assertEqual(f()+3, later)\n', 7, 1, ['f'], 'nameError "later"'),
    'arity': (HEAD.replace('f()', 'f(y)') + '___assertEqual(f()+3, 10)\n', 0, 0, [], 'positionalArity'),
    'assertion': (HEAD + '___assertEqual(f()+3, 11)\n', 7, 1, ['f', HELPER], 'assertionError'),
    'arithmetic_refusal': (HEAD.replace('return x', 'return f') + '___assertEqual(f()+3, later)\n',
                           7, 1, ['f'], 'unsupportedAugmentedAssignment'),
}
REFUSED = {
    'too_long': HEAD + '___assertEqual(f()+3+4+5, 19)\n',
    'right_call': HEAD + '___assertEqual(f()+f(), 14)\n',
    'inner_actual': HEAD + '___assertEqual(f(2)+3, 10)\n',
}


def pinned(corpus, spaces):
    raw = (corpus / PIN).read_bytes()
    physical = raw.splitlines(keepends=True)
    assert len(physical) == 16 and hashlib.sha256(raw).hexdigest() == SHA
    jobs, hashes = [], {}
    for line in range(1, 17):
        prefix = b''.join(physical[:line])
        hashes[line] = hashlib.sha256(prefix).hexdigest()
        try:
            compile(prefix, PIN, 'exec', dont_inherit=True)
        except SyntaxError:
            assert line == 5, line
        else:
            jobs.extend((f'{line}:{mask}', line, mask, prefix.decode('ascii')) for mask in spaces)
    rows = BASE['model']((tag, mask, text) for tag, _, mask, text in jobs)
    for tag, line, mask, text in jobs:
        row = rows[tag]
        BASE['agree'](row)
        env, err, entered, returned = BASE['cpython'](text, spaces[mask])
        calls = sum(line >= threshold for threshold in (10, 13, 16))
        if calls and not has_helper(spaces[mask]):
            assert type(err) is NameError and err.name == HELPER, (tag, err)
            assert 'nameError "___assertEqual"' in row['seeded'] and not row['receipts'], row
            calls = 0
        else:
            assert err is None and row['seeded'] == 'Except.ok ()', row
            assert [call[0] for call in row['receipts']] == ['f', HELPER] * calls, row
            assert all(call[1].endswith('.int 1)') for call in row['receipts'][::2]), row
        assert entered == ['f'] * calls and returned == [1] * calls, (tag, entered, returned)
        assert row['ordinary']['entries'] == [0] * calls, row
        assert row['ordinary']['resumes'] == [1] * calls, row
        assert row['globals']['x'] == env.get('x'), row
    print('Exact pin: +28 admitted prefixes (+16 normals, +12 line-10 lookup faults); four whole normals and three whole lookup faults')
    return {'hashes': hashes, 'observations': rows}


def has_helper(space):
    return HELPER in space or HELPER in space['__builtins__']


def controls(spaces):
    # Test the effectful paths where the real helper is already present; the
    # exact pin tests the complementary missing-helper masks. Do not add it.
    jobs = [(f'{tag}:{mask}', mask, case[0]) for mask, space in spaces.items() if has_helper(space)
            for tag, case in CONTROLS.items()]
    jobs += [(f'{tag}:{mask}', mask, text) for mask in spaces for tag, text in REFUSED.items()]
    rows = BASE['model'](jobs)
    for key, mask, text in jobs:
        tag, _ = key.split(':', 1)
        row = rows[key]
        if tag in REFUSED:
            assert 'compiler' in row, row
            continue
        BASE['agree'](row)
        _, x, entries, receipts, failure = CONTROLS[tag]
        env, error, entered, _ = BASE['cpython'](text, spaces[mask])
        assert row['globals']['x'] == env['x'] == x, row
        assert len(entered) == len(row['ordinary']['entries']) == entries, row
        assert [item[0] for item in row['receipts']] == receipts, row
        if failure is None:
            assert error is None and row['seeded'] == 'Except.ok ()' and row['ordinary']['completion'].endswith('.normal'), row
        else:
            python_kind = NameError if 'nameError' in failure else AssertionError if failure == 'assertionError' else TypeError
            assert type(error) is python_kind, (tag, error)
            ordinary_failure = 'unequalIntegers 10 11' if tag == 'assertion' else failure
            assert failure in row['seeded'] and ordinary_failure in row['ordinary']['completion'], row
            if tag == 'assertion':
                assert 'integerPair 10 11' in row['receipts'][-1][1], row
            if tag == 'arithmetic_refusal':
                assert row['receipts'][0][1].startswith('Except.ok'), row
    print('Separate controls: 8 normals, 24 delivered Python faults, 4 reached model refusals, 21 compiler refusals')
    return rows


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    spaces, _ = BASE['FIXED']['namespaces'](args.corpus)
    actual = pinned(args.corpus, spaces)
    separate = controls(spaces)
    if args.output:
        args.output.write_text(json.dumps(dict(actual=actual, controls=separate), indent=2) + '\n')


if __name__ == '__main__':
    main()
