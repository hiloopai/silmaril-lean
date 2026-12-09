#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Keep the narrow physical-prefix recipes separate from opt-in stock str."""

import argparse
import builtins
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
ATTR = runpy.run_path(str(ROOT / 'scripts/check-python-attribute-actual.py'))
DOC, STOCK = ATTR['DOC'], ATTR['STOCK']
REPLAY = runpy.run_path(str(ROOT / 'scripts/replay-python-legacy.py'))
PIN = 'original/k-python/programs/testobject2.py'
SHA = 'fd7daf581627283a7251383d23285dfc60bd7d826234e087edf2477851b0071c'
OBJECTS = ('a', 'b', 'd', 'prior')
CLASSES = ('A', 'B', 'D')
PASSIVE = 'class B(str): x = 4\nb = B()\n'
CONTROLS = {
    'alias-owner-shadow': PASSIVE + 'D = B\nprior = b\nd = B()\nB = 9\nprior.x = 7\n'
                          'def f(left, right):\n assert left == 7\n return right\nmarker = f(b.x, d.x)\n',
    'actual-base-alias': 'A = str\nclass B(A): pass\nb = B()\nb.x = 9\nassert b.x == 9\n',
    'rebound-base': 'class A: x = 3\nstr = A\nclass B(str): pass\nb = B()\n',
    'rhs-first': PASSIVE + 'prior = b\nd = B()\ndef f():\n global b\n b = d\n prior.y = 8\n return 7\nb.x = f()\nassert b.x == 7\n',
    'rhs-failure': PASSIVE + 'def f():\n b.y = 8\n assert False\nb.x = f()\n',
    'nonempty-construction': 'class B(str): pass\nb = B("text")\n',
    'custom-method': 'A = str\nclass B(A):\n def __init__(self): self.x = 7\nb = B()\n',
    'inherited-native-member': PASSIVE + 'def f(left): return 6\nf(b.upper)\n',
}


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def lean_harness():
    text = STOCK['LEAN']
    text = replace_once(text, '    let space := if tag.startsWith "supplied:" then\n      space.bindGlobal "type" .stockTypeClass else space', '''    let focused := tag.startsWith "focused:"
    let space := if focused && mask.startsWith "stock" then
      Seeded.linkedClassSeed (Seeded.legacySeed placement) (Core.Text.ofString "__main__")
      else space''')
    text = replace_once(text, '    let session := Seeded.moduleSession space context', '''    let session := if focused then Seeded.moduleSession space context else
      { Seeded.callbackSession space heap with classBuilder := Seeded.classStatementBuilder space context }''')
    text = replace_once(text, '("live", toJson (Core.Closure.Class.instanceParts heap obj).isOk)', '''("payload", toJson ((heap.emptyStrPayload? obj).map (fun value => value.points.map UInt32.toNat))),
      ("truth", toJson ((Core.Closure.Value.linkedInstance obj).truth heap)),
      ("live", toJson (Core.Closure.Class.instanceParts heap obj).isOk)''')
    return text


def recipe_sets(corpus):
    focused, _ = DOC['MODEL']['FIXED']['namespaces'](corpus)
    exact = REPLAY['SUPPLEMENTAL']
    extra = re.findall(r'\("(\w+)", \.(?:builtin|exceptionClass|stockObjectClass|stockTypeClass)\b', exact)
    stock = {name: getattr(builtins, name) for name in extra}
    helper = {name: value for name, value in focused['stock_helpers_preamble'].items() if name.startswith('___')}
    supplemental = {}
    for mask, recipe in focused.items():
        if not mask.startswith('stock'):
            supplemental[mask] = recipe
            continue
        frame = dict(recipe['__builtins__'], AssertionError=AssertionError, **stock)
        if mask.endswith('_builtin'):
            names = helper if 'helpers' in mask else focused['stock_preamble']
            frame.update({name: value for name, value in names.items() if name.startswith('___')})
        supplemental[mask] = dict(recipe, __builtins__=frame)
    return {'focused': focused, 'supplemental': supplemental}


def oracle(source, label, recipe):
    code = compile(source, label, 'exec', dont_inherit=True)
    env = dict(recipe, __builtins__=dict(recipe['__builtins__']))
    calls, deliveries, fault = [], [], None

    def trace(frame, event, value):
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        if frame.f_code.co_name in ('f', '__init__') and event in ('call', 'return'):
            calls.append([event, frame.f_code.co_name, None if event == 'call' else value])
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as error:
        fault = dict(kind=type(error).__name__, name=getattr(error, 'name', None), text=str(error))
    finally:
        sys.settrace(None)
    cls = {name: env[name] for name in CLASSES if isinstance(env.get(name), type) and env[name].__module__ != 'builtins'}
    objs = {name: env[name] for name in OBJECTS if name in env and hasattr(env[name], '__dict__')}
    return dict(fault=fault, deliveries=deliveries, calls=calls, marker=env.get('marker'),
                classes={key: [other for other, value in cls.items() if value is obj] for key, obj in cls.items()},
                owners={key: [other for other, value in cls.items() if value is type(obj)] for key, obj in objs.items()},
                aliases={key: [other for other, value in objs.items() if value is obj] for key, obj in objs.items()},
                own={key: list(map(list, vars(obj).items())) for key, obj in objs.items()},
                text={key: list(map(ord, str(obj))) for key, obj in objs.items() if isinstance(obj, str)},
                truth={key: bool(obj) for key, obj in objs.items()})


def verify(key, row, actual):
    tag, mask = key.rsplit('/', 1)
    pane, label = tag.split(':', 1)
    included = mask.startswith('stock') and pane == 'supplemental'
    fault = actual['fault']
    if label == 'custom-method':
        assert 'moduleClassProfile "B"' in row['compiler'], (key, row)
        if included:
            assert fault is None and actual['own']['b'] == [['x', 7]] and actual['calls'][0][:2] == ['call', '__init__'], (key, actual)
        return
    assert 'compiler' not in row, (key, row)
    state = row['ordinary']
    assert state == row['finite'] and state['globals'] == row['globals'], (key, row)
    completions = DOC['ATTR']['BASE']['completions'](row)
    guards = {'nonempty-construction': 'unsupportedPreparedCall',
              'inherited-native-member': 'unsupportedClass'}
    guarded = included and label in guards
    if guarded:
        assert any(guards[label] in c for c in completions), (key, row)
        assert all(not c.endswith('.normal') and c != 'Except.ok ()' for c in completions), (key, row)
    elif fault is None:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row, actual)
    elif fault['kind'] == 'NameError':
        expected = f'nameError "{fault["name"]}"' if fault['name'] else 'missingBuildClass'
        assert all(expected in c for c in completions), (key, row, actual)
    else:
        assert fault['kind'] == 'AssertionError' and all('assertionError' in c for c in completions), (key, row, actual)
    values = row['globals']
    if not guarded:
        for key_, aliases in actual['classes'].items():
            cls = values[key_]
            assert cls['live'] and [k for k in actual['classes'] if values[k]['class'] == cls['class']] == aliases, (key, row, actual)
        for key_ in OBJECTS:
            obj = values[key_]
            if key_ not in actual['own']:
                assert obj is None, (key, row, actual)
                continue
            assert obj['live'] and (row['heap'][obj['dict']] if obj['dict'] is not None else []) == actual['own'][key_], (key, row, actual)
            assert [k for k in actual['own'] if values[k]['instance'] == obj['instance']] == actual['aliases'][key_], (key, row, actual)
            assert [k for k in actual['classes'] if values[k]['class'] == obj['class']] == actual['owners'][key_], (key, row, actual)
            assert obj['payload'] == actual['text'].get(key_) and obj['truth'] == actual['truth'][key_], (key, row, actual)
        assert values['marker'] == actual['marker'], (key, row, actual)
    elif label == 'nonempty-construction':
        assert values['b'] is None and not row['receipts'] and not state['entries'], (key, row)
        assert actual['text']['b'] == list(map(ord, 'text')), (key, actual)
    elif label == 'inherited-native-member':
        assert values['b']['live'] and not state['entries'] and [name for name, _ in row['receipts']] == ['B'], (key, row)
        assert actual['calls'] == [['call', 'f', None], ['return', 'f', 6]], (key, actual)
    if label.startswith(PIN):
        expected = [name for name in ('A', 'B') if values['a' if name == 'A' else 'b'] is not None]
        assert [callee for callee, _ in row['receipts']] == expected, (key, row)
        assert all('Except.ok' in result and 'linkedInstance' in result for _, result in row['receipts']), (key, row)
        assert not state['entries'] and not state['resumes'], (key, row)
    if included and label in ('rhs-first', 'rhs-failure'):
        assert state['entries'] == [values['f']['code']] and len(state['resumes']) == 1, (key, row)
        assert [callee for callee, _ in row['receipts']][-1] == 'f', (key, row)
        assert ('Except.error' if label == 'rhs-failure' else 'Except.ok') in row['receipts'][-1][1], (key, row)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    pin = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert sha256(pin).hexdigest() == SHA
    lines = pin.splitlines(keepends=True)
    prefixes = {f'{PIN}:{n}': b''.join(lines[:n]).decode() for n in range(1, len(lines) + 1)}
    recipes = recipe_sets(args.corpus)
    sources = {f'{pane}:{tag}': src for pane in recipes for tag, src in (prefixes if pane == 'focused' else prefixes | CONTROLS).items()}
    DOC['model'].__globals__['LEAN'] = lean_harness()
    rows = DOC['model'](sources)
    actual = {f'{tag}/{mask}': oracle(src, f'{tag}/{mask}', recipe)
              for tag, src in sources.items() for mask, recipe in recipes[tag.split(':', 1)[0]].items()}
    args.output.write_text(json.dumps(dict(rows=rows, cpython=actual, prefixes=prefixes), indent=2) + '\n')
    assert rows.keys() == actual.keys()
    for key in rows:
        verify(key, rows[key], actual[key])
    for pane, recipe in recipes.items():
        for mask in recipe:
            if pane == 'supplemental' and mask.startswith('stock'):
                for n in range(3, 9):
                    old = rows[f'{pane}:{PIN}:{n-1}/{mask}']
                    new = rows[f'{pane}:{PIN}:{n}/{mask}']
                    assert len(new['heap']) - len(old['heap']) == {3: 1, 4: 2}.get(n, 0), (mask, n, new)
                    changed = [i for i, (a, b) in enumerate(zip(old['heap'], new['heap'])) if a != b]
                    expected = [new['globals']['a' if n == 5 else 'b']['dict']] if n in (5, 7) else []
                    assert changed == expected, (mask, n, changed)
                    for name in OBJECTS:
                        if old['globals'][name] is not None:
                            assert new['globals'][name] == old['globals'][name], (mask, n, name)
            else:
                start = 3 if mask.startswith('stock') else 1
                stop = rows[f'{pane}:{PIN}:{start}/{mask}']
                assert all(rows[f'{pane}:{PIN}:{n}/{mask}'] == stop for n in range(start, 9)), (pane, mask)
    print(f'{len(prefixes)} unchanged physical prefixes; narrow and exact supplemental evidence separated; {len(CONTROLS)*len(recipes["supplemental"])} independent control rows')


if __name__ == '__main__':
    main()
