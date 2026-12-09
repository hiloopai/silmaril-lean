#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Verify the setter identity prerequisite without publishing or invoking a setter."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

BASE = runpy.run_path(str(Path(__file__).with_name('check-python-linked-descriptor.py')))
PINNED = runpy.run_path(str(Path(__file__).with_name('check-python-getter-publication.py')))
DOC = BASE['DOC']
PINS = {name: digest for name, digest in PINNED['PINS'].items() if name.endswith('testsetattr4.py')}
CONDITION = 'self.__class__ is A and instance is b and value == 5'
SETUP = 'class A: pass\nclass B: pass\nother = A()\nb = B()\nx = 0\n'


def program(condition=CONDITION, message='messageMissing', *, setup='', receiver='b', value=5):
    return (SETUP + setup + 'def c(self, instance, value):\n global x\n x += 1\n' +
            f' assert {condition}, {message}\n instance.y = 6\n' + f'c(other, {receiver}, {value})\n')


CONTROLS = {
    'same-instance': program(receiver='prior', setup='prior = b\n'),
    'first-false-skips-later': program('self.__class__ is D and instance is laterMissing and value == 5',
                                      '31', setup='class D: pass\n'),
    'distinct-instances': program(message='32', receiver='prior', setup='prior = B()\n'),
    'after-first-name-fault': program('self.__class__ is A and instance is laterMissing and value == 5'),
    'first-read-fault': program('self.__class__ is classMissing and instance is laterMissing and value == 5'),
    'failure-reads-message': program(receiver='prior', setup='prior = B()\n'),
    'third-false': program(message='value', value=4),
    'instance-not-class': program('self is A and instance is laterMissing', '33'),
    'tuple-success': program(message='(self, instance, value)'),
    'tuple-failure': program(message='(self, instance, value)', receiver='prior', setup='prior = B()\n'),
    'tuple-short-circuit': program('self.__class__ is D and instance is laterMissing and value == 5',
                                   '(self, instance, value)', setup='class D: pass\n'),
    'tuple-no-eager-read': program(message='(self, instance, messageMissing)'),
    'tuple-message-fault': program(message='(self, firstMissing, messageMissing)', value=4),
    'tuple-test-fault': program('self.__class__ is A and instance is laterMissing and value == 5',
                                '(self, instance, messageMissing)'),
}


def oracle(source, label, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, label, 'exec', dont_inherit=True)
    events, fault = [], None

    def trace(frame, event, value):
        if frame.f_code.co_filename == label and frame.f_code.co_name == 'c' and event in ('call', 'return'):
            actual = frame.f_locals
            events.append({'event': event, 'x': env.get('x'), 'self': actual['self'] is env['other'],
                           'instance': actual['instance'] is env['b'], 'value': actual['value'],
                           'y': vars(actual['instance']).get('y')})
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as error:
        fault = {'type': type(error).__name__, 'text': str(error), 'name': getattr(error, 'name', None),
                 'args': [tuple(next(n for n in ('other', 'prior', 'b') if env.get(n) is item)
                                if type(item) not in (int, bool) else item for item in arg)
                          if type(arg) is tuple else arg for arg in error.args]}
        if error.args and type(error.args[0]) is tuple:
            # The CPython repr embeds instance addresses; retain alias observations instead.
            fault['text'] = None
    finally:
        sys.settrace(None)
    return {'fault': fault, 'events': events, 'x': env.get('x'),
            'own': {n: [list(pair) for pair in vars(env[n]).items()] for n in ('other', 'b', 'prior') if n in env}}


def verify(key, row, actual):
    assert 'compiler' not in row, (key, row)
    ordinary = row['ordinary']
    assert ordinary == row['finite'], (key, row)
    completions = DOC['ATTR']['BASE']['completions'](row)
    fault = actual['fault']
    if fault and fault['text'] == '__build_class__ not found':
        assert all('missingBuildClass' in result for result in completions), (key, row)
        assert not actual['events'] and not ordinary['entries'] and not ordinary['resumes'] and not row['receipts'], (key, row)
        return
    # Seeded stops at the explicit linked-instance-actual call, before entering c.
    assert row['seeded'].endswith('.unsupported)'), (key, row)
    assert row['globals']['x'] == 0 and row['heap'][row['globals']['b']['dict']] == [], (key, row)
    result = ordinary['completion']
    payloads = [item for item in ordinary['heap'] if isinstance(item, str) and '.assertionTuple' in item]
    if not fault:
        assert result.endswith('.normal') and not payloads, (key, row)
    elif fault['type'] == 'AssertionError' and key.startswith(('tuple-failure/', 'tuple-short-circuit/')):
        (members,) = fault['args']
        assert members == ('other', 'prior' if key.startswith('tuple-failure/') else 'b', 5), (key, actual)
        cells = [ordinary['globals'][n]['instance'] for n in members[:2]]
        (payload,) = payloads
        for rendered in (result, ordinary['resumes'][0], payload):
            one, two = (rendered.find(f'identity := {{ address := {cell} }}') for cell in cells)
            assert -1 < one < two and rendered.find('.integer 5') > two, (key, rendered)
        assert 'assertionObjectTuple' in result, (key, row)
        assert f'identity := {{ address := {len(ordinary["heap"]) - 1} }}' in payload, (key, row)
    elif fault['type'] == 'AssertionError':
        (scalar,) = fault['args']
        assert 'assertionScalar' in result and f'Value.int {scalar}' in result and not payloads, (key, row)
    else:
        assert fault['type'] == 'NameError' and f'nameError "{fault["name"]}"' in result and not payloads, (key, row)
    entered, resumed = actual['events']
    assert entered['event'] == 'call' and entered['x'] == 0 and entered['self'], (key, actual)
    globals_ = ordinary['globals']
    assert resumed['event'] == 'return' and resumed['x'] == globals_['x'] == actual['x'] == 1, (key, row)
    assert ordinary['entries'] == [globals_['c']['code']] and len(ordinary['resumes']) == 1, (key, row)
    assert row['receipts'][-1][0] == 'c' and '.unsupported' in row['receipts'][-1][1], (key, row)
    assert [name for name, _ in row['receipts']] == ['A', 'B'] + (
        ['B'] if 'prior' in actual['own'] and not entered['instance'] else []) + ['c'], (key, row)
    for key_, fields in actual['own'].items():
        assert ordinary['heap'][globals_[key_]['dict']] == fields, (key, row)
    if 'prior' in actual['own']:
        assert (globals_['b']['instance'] == globals_['prior']['instance']) == entered['instance'], (key, row)
    assert globals_['other']['class'] == globals_['A']['class'], (key, row)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--baseline', action='store_true', help='check the historical compiler cutoff instead of direct-body controls')
    args = parser.parse_args()
    spaces, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    prefixes, incomplete = {}, []
    for name, digest in (PINS.items() if args.baseline else ()):
        raw = (args.corpus / 'tests/python/programs' / name).read_bytes()
        assert sha256(raw).hexdigest() == digest
        for n in range(1, len(raw.splitlines()) + 1):
            label = f'{name}:{n}'
            source = b''.join(raw.splitlines(keepends=True)[:n])
            try:
                compile(source, label, 'exec', dont_inherit=True)
            except IndentationError:
                incomplete.append(label)
            else:
                prefixes[label] = source.decode()
    DOC['model'].__globals__['LEAN'] = BASE['LEAN']
    sources = prefixes if args.baseline else prefixes | CONTROLS
    rows = DOC['model'](sources)
    actual = {f'{label}/{mask}': (PINNED['oracle'] if label in prefixes else oracle)(src, f'{label}/{mask}', env)
              for label, src in sources.items() for mask, env in spaces.items()}
    assert rows.keys() == actual.keys()
    args.output.write_text(json.dumps({'rows': rows, 'cpython': actual, 'incomplete': incomplete,
                                       'prefixes': {k: sha256(v.encode()).hexdigest() for k, v in prefixes.items()}},
                                      indent=2) + '\n')
    for key, row in rows.items():
        label, mask = key.rsplit('/', 1)
        reached = actual[key]
        if label in CONTROLS:
            verify(key, row, reached)
            continue
        name, line = label.rsplit(':', 1)
        first, store = (4, 10) if name.startswith('modified/') else (2, 8)
        if int(line) < first:
            assert DOC['ATTR']['BASE']['normal'](row) and not row['receipts'], (key, row)
            continue
        assert 'moduleClassProfile "A"' in row['compiler'], (key, row)
        if not mask.startswith('stock'):
            assert reached['fault']['text'] == '__build_class__ not found' and not reached['events'], (key, reached)
        elif int(line) >= store:
            PINNED['verify_full_oracle'](name, reached, True)
        else:
            assert reached['fault'] is None and all(e['name'] != '__set__' for e in reached['events']), (key, reached)
    print(f'{len(prefixes) + len(incomplete)} physical prefixes, {len(incomplete)} incomplete; '
          f'{(len(sources) - len(prefixes)) * len(spaces)} controls')


if __name__ == '__main__':
    main()
