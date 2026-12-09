#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare checked stock exception-class assertions with CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
PREVIOUS = runpy.run_path(str(ROOT / 'scripts/check-python-try-delete-name.py'))
REPLAY = PREVIOUS['REPLAY']
H = PREVIOUS['PREVIOUS']['H']
NAMES = (*PREVIOUS['NAMES'], 'Exception')
LEAN = PREVIOUS['LEAN'].replace('["before", "after", "e", "late", "marker"]', json.dumps(NAMES))
PINS = {
    'original/k-python/programs/testtry4.py': '1468bb835fd754e82cee5110eee0c1a5206e914204882b3698f2e02668ab7a05',
    'original/k-python/programs/testtry5.py': '2c8ff6601b87fe620195500728628a3414906717325e26c9785ec4414a36da1a',
}
CONTROLS = {
    'actual-subclass': b'''try:
    raise TypeError
except Exception as e:
    assert e.__class__ == TypeError
    marker = 2
''',
    'unequal': b'''try:
    raise TypeError
except Exception as e:
    marker = 2
    assert e.__class__ == Exception
    after = 3
finally:
    late = 4
''',
    'right-missing': b'''try:
    raise Exception
except Exception as e:
    marker = 2
    assert e.__class__ == Missing
    after = 3
''',
    'left-missing': b'''try:
    raise Exception
except Exception as e:
    marker = 2
    del e
    assert e.__class__ == Missing
    after = 3
''',
    'right-rebound': b'''try:
    raise Exception
except Exception as e:
    Exception = 7
    marker = 2
    assert e.__class__ == Exception
    after = 3
''',
    'left-rebound': b'''try:
    raise Exception
except Exception as e:
    e = 7
    marker = 2
    assert e.__class__ == Missing
    after = 3
''',
}
OUTSIDE = b'''try:
    raise Exception
except Exception as e:
    assert e.__context__.__class__ == Exception
'''


def observe(tag, raw, recipe, split):
    module = dict(recipe['__builtins__'])
    child = {'__name__': 'builtins', '__build_class__': __build_class__} if split else module
    env = dict(recipe, __builtins__=module)
    code = compile(raw, tag, 'exec', dont_inherit=True)
    events, actual_classes = [], []
    lines = raw.splitlines()

    def trace(frame, event, args):
        if frame.f_code is code:
            if event == 'call':
                assert frame.f_builtins is module
                env['__builtins__'] = child
            elif event == 'exception':
                error = args[1]
                events.append((frame.f_lineno, type(error).__name__, getattr(error, 'name', None)))
            elif event == 'line' and b'assert ' in lines[frame.f_lineno - 1] and 'e' in env:
                actual_classes.append(type(env['e']).__name__)
        elif frame.f_code.co_filename == tag and event == 'call':
            raise AssertionError('no user child frame in this module suite')
        return trace

    terminal = None
    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        exec(code, env)
    except Exception as error:
        terminal = (type(error).__name__, getattr(error, 'name', None))
    finally:
        sys.settrace(previous)
    return dict(terminal=terminal, events=events, actualClasses=actual_classes, caughtName='e' in env,
                globals={n: env[n] if type(env.get(n)) is int else None for n in NAMES})


def check(tag, lane, row, oracle):
    broad = lane.startswith(('split:', 'projected:'))
    assert row['sameProvider'] and row['calls'] == []
    assert row['cells'] == int(lane.startswith('split:')) and row['ordinary']['cells'] == row['cells']
    for view in (row, row['ordinary']):
        assert dict(view['globals']) == oracle['globals'], (tag, lane, view, oracle)
        assert view['caughtName'] == oracle['caughtName'] == False
    ordinary, seeded = row['ordinary']['completion'], row['completion']
    terminal = oracle['terminal']
    if broad and tag.endswith('-rebound'):
        # Model refusal, not a fabricated Python error or forced False.
        assert ordinary.endswith('.scalarProfile') and seeded.endswith('.unsupported)'), (tag, lane, row)
        assert terminal == (('AssertionError', None) if tag == 'right-rebound' else ('NameError', 'Missing'))
    elif terminal is None:
        assert ordinary.endswith('.normal') and seeded == 'Except.ok ()', (tag, lane, row)
    elif terminal[0] == 'NameError':
        assert all(f'nameError "{terminal[1]}"' in status for status in (ordinary, seeded)), (tag, lane, row)
    else:
        assert terminal == ('AssertionError', None) and ordinary.endswith('.assertionError'), (tag, lane, row)
        assert 'ModuleFailure.raised' in seeded and 'Raised.assertionError' in seeded, (tag, lane, row)
    if tag in PINS:
        assert oracle['actualClasses'] == (['Exception'] if broad else [])
        assert oracle['events'] == ([(2, 'Exception', None)] if broad else
                                   [(2, 'NameError', 'Exception'), (3, 'NameError', 'Exception')])
    if broad and tag in ('actual-subclass', 'unequal'):
        assert oracle['actualClasses'] == ['TypeError']
    if broad and tag in ('left-missing', 'right-missing'):
        assert terminal == ('NameError', 'e' if tag == 'left-missing' else 'Missing')


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--observe-only', action='store_true')
    args = parser.parse_args()
    pins = {pin: (args.corpus / 'tests/python/programs' / pin).read_bytes() for pin in PINS}
    assert {pin: hashlib.sha256(raw).hexdigest() for pin, raw in pins.items()} == PINS
    focused = PREVIOUS['PREVIOUS']['focused'](args.corpus)[0]
    stock = H['recipes'](args.corpus)
    recipes = {f'{lane}:{mask}': recipe for lane in ('projected', 'split') for mask, recipe in stock.items()}
    recipes.update({f'focused:{mask}' if mask.startswith('stock') else mask: recipe
                    for mask, recipe in focused.items()})
    cases = {**pins, **CONTROLS, 'chained-attribute-refused': OUTSIDE}
    snippets = []
    for i, (tag, raw) in enumerate(cases.items()):
        text = raw.decode()
        _, mark, body = H['EMIT'](ast.parse(text), text).partition('public def pythonSource')
        assert mark
        snippets.append(f'section\nopen Source\nprivate def p{i}' + body.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval audit {json.dumps(tag)} p{i}\nend\n')
    model = REPLAY['run_batch'](ROOT, LEAN, snippets)
    oracle = {tag: {lane: observe(tag, raw, recipe, lane.startswith('split:'))
                    for lane, recipe in recipes.items()} for tag, raw in cases.items()}
    args.output.write_text(json.dumps(dict(lean=model, cpython=oracle), indent=2) + '\n')
    if args.observe_only:
        return
    assert 'refused' in model['chained-attribute-refused']
    for tag in (*PINS, *CONTROLS):
        assert model[tag]['checkedSuite'] and not model[tag]['checkedCalls'], (tag, model[tag])
        for lane, expected in oracle[tag].items():
            check(tag, lane, model[tag][lane], expected)
    print(f'{len(PINS)} whole pins, {len(CONTROLS)} reached controls, 1 compiler refusal; 7 focused and 8 broad stock lanes')


if __name__ == '__main__':
    main()
