#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare saved-RHS linked descriptor stores with CPython physical prefixes."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

SUITE = runpy.run_path(str(Path(__file__).with_name('check-python-class-suite-instance.py')))
DOC, PIN, DIGEST = (SUITE[k] for k in ('DOC', 'PIN', 'DIGEST'))
WATCH = ('A', 'B', 'D', 'b', 'saved', 'prior', 'other', 'seen', 'x')
LEAN = SUITE['LEAN'].replace('"A", "B", "D", "b", "<lambda>"',
    '"A", "B", "D", "b", "c", "saved", "prior", "other", "seen", "<lambda>"').replace(
    '["A", "D", "B", "saved"].filterMap', '["A", "D", "B", "saved", "seen"].filterMap').replace(
    '("live", toJson (Core.Closure.Class.instanceParts heap obj).isOk)]',
    '''("live", toJson (Core.Closure.Class.instanceParts heap obj).isOk),
      ("dict", toJson ((Core.Closure.Class.instanceParts heap obj).toOption.bind
        fun (_, dictionary, _) => dictionary.map (·.address)))]''')


def program(getter, rhs, actual='b', setup='', tail=''):
    def body(source):
        return ''.join('  ' + line + '\n' for line in source.splitlines())
    return ('class A:\n def __get__(self, instance, owner):\n' + body(getter) +
            'class B: y = A()\nx = 0\nb = B()\n' + setup +
            'def c():\n' + body(rhs) + f'{actual}.y.z = c()\n' + tail)


COUNT = 'global x\nx += 1\n'
CONTROLS = {
    'rhs-fault': program(COUNT + 'return self', COUNT + 'assert False', actual='missing'),
    'missing-receiver': program(COUNT + 'return self', COUNT + 'return 4', actual='missing'),
    'getter-fault': program(COUNT + 'self.z = 8\nassert False', COUNT + 'return 4'),
    'returned-other': program(COUNT + 'return other', COUNT + 'return 4', setup='other = A()\n'),
    'returned-receiver': program(COUNT + 'return instance', COUNT + 'return 5'),
    'live-owner': program(COUNT + 'global seen\nseen = owner\nreturn self',
                          COUNT + 'global B\nB = 9\nreturn 4', setup='saved = B\n'),
    'live-member': program(COUNT + 'return self', COUNT + 'B.y = 9\nreturn 4'),
    'own-shadow': program(COUNT + 'return self', COUNT + "b.__dict__ = {'y': 9}\nreturn 4"),
    'live-receiver': program(COUNT + 'return instance', COUNT + 'global b\nb = other\nreturn 4',
                             setup='prior = b\nother = B()\n'),
}


def oracle(source, label, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, label, 'exec', dont_inherit=True)
    retained, events, deliveries = {}, [], []
    fault = None

    def identity(value):
        return retained.setdefault(id(value), (len(retained), value))[0]

    def view(value):
        if type(value) in (int, bool, str, type(None)):
            return value
        if type(value) is type:
            return {'kind': 'class', 'identity': identity(value)}
        return {'kind': 'instance', 'identity': identity(value), 'class': identity(type(value)),
                'fields': [list(pair) for pair in vars(value).items()]}

    def trace(frame, event, value):
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        if frame.f_code.co_filename == label and frame.f_code.co_name in ('c', '__get__'):
            if event in ('call', 'return'):
                item = {'event': event, 'name': frame.f_code.co_name, 'x': env.get('x')}
                if event == 'call' and item['name'] == '__get__':
                    item['actuals'] = [view(frame.f_locals[name]) for name in ('self', 'instance', 'owner')]
                if event == 'return':
                    item['value'] = view(value)
                events.append(item)
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as error:
        fault = {'type': type(error).__name__, 'text': str(error), 'name': getattr(error, 'name', None)}
    finally:
        sys.settrace(None)
    owner = env.get('saved', env.get('B'))
    return {'globals': {key: view(env.get(key)) for key in WATCH}, 'events': events,
            'member': view(vars(owner).get('y')) if type(owner) is type else None,
            'fault': fault, 'deliveries': deliveries}


def verify(key, row, actual, expected_receipts=None):
    assert 'compiler' not in row, (key, row)
    ordinary = row['ordinary']
    assert ordinary == row['finite'], (key, row)
    assert row['globals'] == ordinary['globals'] and row['heap'] == ordinary['heap'], (key, row)
    assert row['suites'] == row['ordinarySuites'] == row['finiteSuites'], (key, row)
    fault = actual['fault']
    completions = DOC['ATTR']['BASE']['completions'](row)
    if not fault:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    elif fault['text'] == '__build_class__ not found':
        assert all('missingBuildClass' in s for s in completions), (key, row)
    elif fault['type'] == 'NameError':
        assert all(f'nameError "{fault["name"]}"' in s for s in completions), (key, row)
    elif fault['type'] == 'AssertionError':
        assert all('assertionError' in s for s in completions), (key, row)
    elif fault['type'] == 'AttributeError':
        payload = re.compile(r'points :=\s*\[\s*' + r',\s*'.join(map(str, map(ord, fault['text']))) + r'\s*\]')
        assert all('attributeError' in s and payload.search(s) for s in completions), (key, row)
    else:
        raise AssertionError((key, row, actual))

    aliases = {}
    def tie(wanted, observed):
        assert aliases.setdefault(wanted, observed) == observed and len(set(aliases.values())) == len(aliases), (key, aliases)

    def match(wanted, observed):
        if not isinstance(wanted, dict):
            assert wanted == observed, (key, wanted, observed)
        elif wanted['kind'] == 'class':
            assert observed['live'], (key, observed)
            tie(wanted['identity'], observed['class'])
        else:
            assert observed['live'], (key, observed)
            tie(wanted['identity'], observed['instance'])
            tie(wanted['class'], observed['class'])
            fields = [] if observed['dict'] is None else row['heap'][observed['dict']]
            assert fields == wanted['fields'], (key, row, wanted)

    for name in WATCH:
        match(actual['globals'][name], row['globals'][name])
    owner = 'saved' if 'saved' in row['suites'] else 'B'
    member = actual['member']
    if owner in row['suites']:
        field = dict(row['suites'][owner]['fields'])['y']
        if isinstance(member, dict):
            tie(member['identity'], field['identity'])
            tie(member['class'], field['class'])
            assert field['fields'] == member['fields'], (key, actual, row)
        else:
            assert member == field, (key, row)
    entered = [e for e in actual['events'] if e['event'] == 'call']
    names = [e['name'] for e in entered]
    if names:
        assert names in (['c'], ['c', '__get__'], ['c', '__get__', '__get__']), (key, actual)
        assert entered[0]['x'] == 0, (key, actual)
        assert ordinary['entries'] == [row['globals']['c']['code']] + (
            [row['globals']['A']['method'][1][0]] * (len(names) - 1)), (key, row)
        for counter, entry in enumerate(entered[1:], 1):
            self_, receiver, owner_actual = entry['actuals']
            assert entry['x'] == counter, (key, actual)
            if isinstance(member, dict):
                assert self_['identity'] == member['identity'], (key, actual)
            assert receiver['identity'] == actual['globals']['b']['identity'], (key, actual)
            assert owner_actual['identity'] == receiver['class'], (key, actual)
    assert len(names) == len(ordinary['entries']) == len(ordinary['resumes']), (key, row, actual)
    if not names:
        expected_receipts = []
    elif expected_receipts is None:
        constructors = (['B', 'A'] if key.startswith('returned-other/') else
                        ['B', 'B'] if key.startswith('live-receiver/') else ['B'])
        expected_receipts = constructors + names
    assert [name for name, _ in row['receipts']] == expected_receipts, (key, row)
    calls = [value for name, value in row['receipts'] if name in ('c', '__get__')]
    assert len(calls) == len(names), (key, row)
    for observed, resumed, event in zip(calls, ordinary['resumes'],
                                            [e for e in actual['events'] if e['event'] == 'return']):
        result = event['value']
        if isinstance(result, dict):
            witness = f'identity := {{ address := {aliases[result["identity"]]} }}'
            assert witness in observed and witness in resumed, (key, row)
        elif type(result) is int:
            assert resumed == result and re.search(r'\.int ' + str(result) + r'\b', observed), (key, row)
        elif fault:
            assert 'Except.error' in observed and 'assertionError' in resumed, (key, row)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    spaces, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    prefixes, incomplete = {}, []
    for n in range(1, len(raw.splitlines()) + 1):
        source = b''.join(raw.splitlines(keepends=True)[:n])
        try:
            compile(source, PIN, 'exec', dont_inherit=True)
        except IndentationError:
            incomplete.append(n)
        else:
            prefixes[f'{PIN}:{n}'] = source
    model = DOC['model']
    model.__globals__['LEAN'] = LEAN
    cases = prefixes | CONTROLS
    rows = model(cases)
    cpython = {f'{tag}/{mask}': oracle(src, f'{tag}/{mask}', env)
               for tag, src in cases.items() for mask, env in spaces.items()}
    args.output.write_text(json.dumps({'rows': rows, 'cpython': cpython, 'incomplete': incomplete}, indent=2) + '\n')
    for key, row in rows.items():
        tag, _ = key.rsplit('/', 1)
        if tag in CONTROLS or tag in (f'{PIN}:21', f'{PIN}:22', f'{PIN}:23'):
            verify(key, row, cpython[key])
    print(f'{len(prefixes) + len(incomplete)} physical prefixes, {len(incomplete)} incomplete; {len(CONTROLS) * len(spaces)} controls')


if __name__ == '__main__':
    main()
