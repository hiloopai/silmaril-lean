#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the fresh getter, reached attribute and bare assertion at readback."""

import argparse
import json
from pathlib import Path
import runpy

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-linked-descriptor.py')))
DOC, PIN, DIGEST, PROGRAM, COUNT = (BASE[key] for key in ('DOC', 'PIN', 'DIGEST', 'program', 'COUNT'))


def scenario(getter, tail, setup=''):
    return PROGRAM(COUNT + getter, COUNT + 'return 4', setup=setup, tail=tail)


# Distinct second return must be read, not the object written by the store.
OTHER = 'other = A()\n'
SWAP = 'prior = other\nother = A()\n'
STORE_CALLS = ['B', 'c', '__get__']
READ_CALLS = [*STORE_CALLS, '__get__']
CONTROLS = {
    'different-return': (scenario('return other', 'prior = other\nother = D()\nassert b.y.z == 9\n',
                                  'class D: z = 9\n' + OTHER), ['B', 'A', 'c', '__get__', 'D', '__get__'], None, 3),
    'different-return-bool': (scenario('return other', 'prior = other\nother = D()\nassert b.y.z == 1\n',
                                       'class D: z = True\n' + OTHER), ['B', 'A', 'c', '__get__', 'D', '__get__'], None, 3),
    'absent-z': (scenario('return other', SWAP + 'assert b.y.z == 4\n', OTHER),
                 ['B', 'A', 'c', '__get__', 'A', '__get__'], 'AttributeError', 3),
    'false-assertion': (scenario('return self', 'assert b.y.z == 5\n'), READ_CALLS, 'AssertionError', 3),
    'getter-fault-after-effects': (scenario('self.touch = x\nassert x == 2\nreturn self', 'assert b.y.z == 4\n'),
                                   READ_CALLS, 'AssertionError', 3),
    'read-own-shadow': (scenario("instance.__dict__ = {'y': 9}\nreturn self", 'assert b.y.z == 4\n'),
                        STORE_CALLS, 'AttributeError', 2),
    'read-live-member': (scenario('global seen\nseen = self\nowner.y = 9\nreturn self', 'assert b.y.z == 4\n'),
                         STORE_CALLS, 'AttributeError', 2),
}


def verify_case(key, row, actual, receipts, fault, counter):
    BASE['verify'](key, row, actual, receipts)
    if actual['fault'] and actual['fault']['text'] == '__build_class__ not found':
        return
    assert (actual['fault'] or {}).get('type') == fault and row['globals']['x'] == counter, (key, actual, row)
    entered = [e['name'] for e in actual['events'] if e['event'] == 'call']
    assert entered == ['c'] + ['__get__'] * (counter - 1), (key, actual)
    results = [value for name, value in row['receipts'] if name == '__get__']
    if key.startswith(PIN + ':23/'):
        first, second = [e['value'] for e in actual['events'] if e['event'] == 'return' and e['name'] == '__get__']
        assert first['identity'] == second['identity'] == actual['member']['identity'], (key, actual)
        assert first['fields'] == [] and second['fields'] == [['z', 2]], (key, actual)
        assert actual['globals']['b']['fields'] == [], (key, actual)
    elif key.startswith(('absent-z/', 'different-return')):
        assert row['globals']['prior']['instance'] != row['globals']['other']['instance'], (key, row)
        assert row['heap'][row['globals']['prior']['dict']] == [['z', 4]], (key, row)
        assert not row['heap'][row['globals']['other']['dict']], (key, row)
        if fault is None:
            field = dict(row['globals']['D']['fields'])['z']
            if key.startswith('different-return-bool/'):
                assert field.endswith('Value.bool true)'), (key, row)
            else:
                assert field == 9, (key, row)
        assert all('Except.ok' in result for result in results), (key, row)
    elif key.startswith('getter-fault-after-effects/'):
        assert 'Except.ok' in results[0] and 'Except.error' in results[1], (key, row)
        assert dict(dict(row['suites']['B']['fields'])['y']['fields']) == {'touch': 3, 'z': 4}, (key, row)
    elif key.startswith('false-assertion/'):
        assert all('Except.ok' in result for result in results), (key, row)
        assert actual['fault']['text'] == '', (key, actual)
    elif key.startswith('read-live-member/'):
        assert dict(row['suites']['B']['fields'])['y'] == 9, (key, row)
        assert row['heap'][row['globals']['seen']['dict']] == [['z', 4]], (key, row)
    elif key.startswith('read-own-shadow/'):
        assert row['heap'][row['globals']['b']['dict']] == [['y', 9]], (key, row)
        assert dict(row['suites']['B']['fields'])['y']['fields'] == [['z', 4]], (key, row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert BASE['sha256'](raw).hexdigest() == DIGEST
    spaces, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    prefixes, incomplete = {}, []
    for n in range(1, len(raw.splitlines()) + 1):
        src = b''.join(raw.splitlines(keepends=True)[:n])
        try:
            compile(src, PIN, 'exec', dont_inherit=True)
        except IndentationError:
            incomplete.append(n)
        else:
            prefixes[f'{PIN}:{n}'] = src
    cases = prefixes | {key: spec[0] for key, spec in CONTROLS.items()}
    DOC['model'].__globals__['LEAN'] = BASE['LEAN']
    rows = DOC['model'](cases)
    actual = {f'{tag}/{mask}': BASE['oracle'](src, f'{tag}/{mask}', env)
              for tag, src in cases.items() for mask, env in spaces.items()}
    args.output.write_text(json.dumps({'rows': rows, 'cpython': actual, 'incomplete': incomplete}, indent=2) + '\n')
    for key, row in rows.items():
        tag = key.rsplit('/', 1)[0]
        if tag in CONTROLS:
            verify_case(key, row, actual[key], *CONTROLS[tag][1:])
        elif tag == f'{PIN}:23':
            verify_case(key, row, actual[key], READ_CALLS, None, 3)
        elif tag in (f'{PIN}:21', f'{PIN}:22'):
            verify_case(key, row, actual[key], STORE_CALLS, None, 2)
    print(f'{len(prefixes) + len(incomplete)} physical prefixes, {len(incomplete)} incomplete; {len(CONTROLS) * len(spaces)} controls')


if __name__ == '__main__':
    main()
