#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare checked exact bytes assertions with CPython 3.13.5."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import sys

REPLAY = runpy.run_path(str(Path(__file__).with_name('check-python-fixed-keyword-collector.py')))
PIN = 'tests/python/programs/original/k-python/programs/testbytes1.py'
DIGEST = '14930fca00ab041c8611cdc613272a81717ffa03b520f8abc741dd6857669580'


def oracle(source, initial):
    space = dict(initial, __builtins__=dict(initial['__builtins__']))
    try:
        exec(compile(source, PIN, 'exec', dont_inherit=True, optimize=0), space)
    except AssertionError as error:
        if not error.args:
            return 'assertion', None, space.get('result')
        assert len(error.args) == 1 and type(error.args[0]) is bytes
        return 'bytes', list(error.args[0]), space.get('result')
    except NameError as error:
        return 'name', error.name, space.get('result')
    return 'normal', None, space.get('result')


def check(row, expected, captured=False):
    assert row['ordinary'] == row['finite'], row
    assert not row['ordinary']['entries'] and not row['receipts'], row
    assert len(row['heap']) == int(captured) and row['ordinary']['heap'] == row['heap'], row
    kind, payload, reached = expected
    assert row['ordinary']['globals']['result'] == row['globals']['result'] == reached, row
    ordinary = row['ordinary']['completion']
    seeded = row['seeded']
    if kind == 'normal':
        assert ordinary.endswith('.normal') and seeded.startswith('Except.ok'), row
    elif kind == 'assertion':
        assert 'assertionError' in ordinary and 'assertionError' in seeded, row
    elif kind == 'name':
        assert f'nameError "{payload}"' in ordinary and f'nameError "{payload}"' in seeded, row
    else:
        assert kind == 'bytes'
        for completion in (ordinary, seeded):
            match = re.search(r'assertionBytes\s+\[([0-9,\s]*)\]', completion)
            assert match is not None, row
            assert [int(n) for n in re.findall(r'\d+', match[1])] == payload, row


def controls():
    cases = {
        'unsigned_and_prefix': (r"assert b'' < b'\x00' < b'\x00\xff' < b'\x80' <= b'\xff'" + '\n',
                                ('normal', None, 2)),
        'concat_order': (r"assert (b'a' + b'\x00') + b'\xff' == b'a\x00' b'\xff'" + '\n',
                         ('normal', None, 2)),
        'middle_reused': ("assert b'c' > b'b' < b'c' != b'a'\n", ('normal', None, 2)),
        'chain_stops': ("assert not b'c' < b'b' < b'a'\n", ('normal', None, 2)),
        'failure_empty': ("assert b'abc' < b'ab'\n", ('assertion', None, 1)),
        'failure_latter_link': ("assert b'a' < b'b' > b'c'\n", ('assertion', None, 1)),
        'failure_octets': (r"assert b'aa' == b'bb', b'\xff\x00' + b'\x80'" + '\n', ('bytes', [255, 0, 128], 1)),
        'failure_empty_bytes_payload': ("assert b'a' == b'b', b''\n", ('bytes', [], 1)),
        'skip_message': ("assert b'a' != b'b', absent\n", ('normal', None, 2)),
        'message_error': ("assert b'aa' == b'bb', absent\n", ('name', 'absent', 1)),
    }
    refused = {
        'mixed_text': "assert b'a' != 'a'\n",
        'identity': "assert b'a' is not b'b'\n",
        'membership': "assert b'a' in b'abc'\n",
        'repeat': "assert b'a' * 3 == b'aaa'\n",
        'unchecked_late_link': "assert not b'b' < b'a' < absent\n",
    }
    sources = {tag: 'result = 1\n' + source + 'result = 2\n' for tag, (source, _) in cases.items()} | refused
    rows = REPLAY['rows_for']((tag, 'true_empty', source) for tag, source in sources.items())
    for tag, (_, expected) in cases.items():
        assert oracle(sources[tag], {'__builtins__': {}}) == expected, tag
        check(rows[tag], expected)
    for tag in refused:
        assert 'compiler' in rows[tag], (tag, rows[tag])
    print(f'supplied controls: {len(cases)} admitted, {len(refused)} compiler refusals')


def pinned(corpus, output):
    raw = (corpus / PIN).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    lines = raw.splitlines(keepends=True)
    spaces, _ = REPLAY['namespaces'](corpus)
    cases, hashes = [], {}
    for n in range(1, len(lines) + 1):
        prefix = b''.join(lines[:n])
        hashes[n] = hashlib.sha256(prefix).hexdigest()
        cases.extend((f'{n}:{mask}', mask, prefix.decode('ascii')) for mask in spaces)
    rows = REPLAY['rows_for'](cases)
    for tag, mask, source in cases:
        completion = oracle(source, spaces[mask])
        assert completion == ('normal', None, None), (tag, completion)
        check(rows[tag], completion, captured=mask.startswith('stock'))
    if output:
        output.write_text(json.dumps({'prefix_hashes': hashes, 'observations': rows}, indent=2) + '\n')
    print(f'{len(lines)} physical prefixes / {len(rows)} admitted normal observations per runner; '
          'zero delivered faults, model refusals, function entries or receipts')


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
