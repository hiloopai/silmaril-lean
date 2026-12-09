#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Physical-prefix and live-identity checks for checked stock class suites."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

GETTER = runpy.run_path(str(Path(__file__).with_name('check-python-getter-publication.py')))
DOC = GETTER['DOC']
PIN = 'original/k-python/programs/testsetattr6.py'
DIGEST = GETTER['PINS'][PIN]
GETTER_SOURCE = GETTER['GETTER']
CLASSES = ('A', 'D', 'B', 'saved')

LEAN = GETTER['LEAN'].replace('"A", "B", "<lambda>"', '"A", "B", "D", "b", "<lambda>"').replace(
    'private def observeData', '''private def suiteValue (heap : Core.Closure.Heap) : Core.Closure.SuiteField → Json
  | .scalar (.scalar (.int n)) | .replacedInstance _ (.scalar (.int n)) => toJson n
  | .scalar (.scalar .none) | .replacedInstance _ (.scalar .none) => Json.null
  | .scalar (.scalar (.bool b)) | .replacedInstance _ (.scalar (.bool b)) => toJson b
  | .ownScalarWrite value => atom value
  | .scalar value | .replacedInstance _ value => toJson (reprStr value)
  | .classRef id => Json.mkObj [("kind", toJson "class"), ("identity", toJson id.address)]
  | .instanceRef instanceValue =>
    let fields := (Core.Closure.Class.instanceParts heap instanceValue).toOption.map fun (_, _, fields) =>
      fields.map fun (name, value) => (atom name, atom value)
    Json.mkObj [("kind", toJson "instance"), ("identity", toJson instanceValue.identity.address),
      ("class", toJson instanceValue.classId.address), ("fields", toJson fields)]
private def suiteViews (heap : Core.Closure.Heap) (get : String → Option Core.Closure.Value) : Json :=
  Json.mkObj (["A", "D", "B", "saved"].filterMap fun name => do
    let .linkedClass cls ← get name | none
    let live ← heap.liveClassDefinition cls
    let fields := live.suiteNamespace.map fun fields => fields.map fun (key, value) => (key, suiteValue heap value)
    return (name, Json.mkObj [("identity", toJson live.identity.address), ("fields", toJson fields)]))
private def suiteGuard (heap : Core.Closure.Heap) (get : String → Option Core.Closure.Value) : Json :=
  match get "b", get "B" with
  | some v@(.linkedInstance obj), some (.linkedClass cls) =>
    if obj.classId == cls.identity && cls.suiteNamespace.isSome then
      let key := Core.Text.ofString "y"
      toJson (match Core.Closure.Class.readAttribute heap v "y", Core.Closure.Class.storeAttribute heap v "y" (.int 7),
          Core.Closure.Class.observeScalarField heap cls "y", Core.Closure.Class.ProxyNamespace.ownContains heap (.linkedClass cls) key with
        | .error .unsupportedClass, .error .unsupportedClass, .error .unsupportedClass, .ok true => true
        | _, _, _, _ => false)
    else Json.null
  | _, _ => Json.null
private def suitesFromState {scope : Source.Scope} : State scope → Json
  | .finished session _ => suiteViews session.heap session.globals
  | _ => Json.null
private def observeData''').replace(
    '      ("proxyKeys",', '''      ("suites", suiteViews reached.heap
        (Seeded.generatorGlobals reached.residual { context with heap := reached.heap })),
      ("suiteGuard", suiteGuard reached.heap
        (Seeded.generatorGlobals reached.residual { context with heap := reached.heap })),
      ("ordinarySuites", suitesFromState (runPrefix compiled.table 512 start).2),
      ("finiteSuites", suitesFromState (runPrefixFinite rows 512 start).2),
      ("proxyKeys",''')

CONTROLS = {
    'alias-order': GETTER_SOURCE + 'class B:\n before = 1\n y = A()\n alias = y\n second = A()\n before = 3\nsaved = B\nb = B()\n',
    'select-local': 'class A: pass\nclass D: pass\nclass B:\n A = D\n y = A()\n',
    'fallback-before-local': 'class A: pass\nclass D: pass\nclass B:\n y = A()\n A = D\n other = A()\n',
    'global-rebind': 'class A: pass\nclass D: pass\nA = D\nclass B: y = A()\n',
    'rebind-during-init': 'class D: pass\nclass A:\n def __init__(self):\n  global A\n  A = D\nclass B:\n y = A()\n second = A()\n',
    'real-init': 'class A:\n def __init__(self): self.z = 6\nclass B: y = A()\n',
    'publication-after-global-write': 'class A:\n def __init__(self):\n  global B\n  B = 4\nclass B: y = A()\n',
    'replace-in-place': 'class A: pass\nclass B:\n y = A()\n other = y\n y = 0\n',
    'first-fault-old-binding': 'x = 0\nclass A:\n def __init__(self):\n  global x\n  x += 1\n  assert False\nB = 9\nclass B:\n y = A()\n other = missing()\n',
    'later-fault-no-publication': 'x = 0\nclass A:\n def __init__(self):\n  global x\n  x += 1\nclass B:\n y = A()\n other = missing()\n',
    'missing': 'class B: y = missing()\n',
    'noncallable-global': 'A = 6\nclass B: y = A()\n',
    'noncallable-local': 'class A: pass\nclass B:\n A = 7\n y = A()\n',
    'init-arity': 'class A:\n def __init__(self, arg): pass\nclass B: y = A()\n',
    'init-result': 'class A:\n def __init__(self): return 5\nclass B: y = A()\n',
    'module-not-class-globals': 'x = 1\nclass A:\n def __init__(self): assert x == 1\nclass B:\n x = 2\n y = A()\n',
}


def oracle(source, label, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, label, 'exec', dont_inherit=True)
    calls, fault, deliveries = [], None, []
    when_fields, identities = {}, {}

    def token(value):
        return identities.setdefault(id(value), len(identities))

    def view(value):
        kind = type(value)
        if kind in (int, bool, str, type(None)):
            return value
        if kind is type:
            return {'kind': 'class', 'identity': token(value)}
        return {'kind': 'instance', 'identity': token(value), 'class': token(kind),
                'fields': list(vars(value).items())}

    def trace(frame, event, value):
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        if frame.f_code.co_filename == label and frame.f_code is not code:
            name = frame.f_code.co_name
            if event in ('call', 'return'):
                item = {'event': event, 'name': name, 'counter': env.get('x')}
                if name == 'B' and event == 'return':
                    when_fields.update({key: view(v) for key, v in frame.f_locals.items()
                                        if not key.startswith('__')})
                if name in ('__init__', '__get__') and 'self' in frame.f_locals:
                    item['receiver'] = view(frame.f_locals['self'])
                if name == 'c' and event == 'return':
                    item['value'] = value
                calls.append(item)
        return trace

    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as error:
        fault = {'type': type(error).__name__, 'text': str(error), 'name': getattr(error, 'name', None)}
    finally:
        sys.settrace(None)
    classes = {key: {'identity': token(value), 'fields': [[name, view(v)] for name, v in vars(value).items()
                                                        if not name.startswith('__')]}
               for key in CLASSES if type(value := env.get(key)) is type}
    return {'classes': classes, 'own-at-suite-exit': when_fields, 'events': calls, 'fault': fault,
            'deliveries': deliveries, 'counter': env.get('x'), 'B_scalar': env.get('B') if type(env.get('B')) is int else None}


def verify_namespaces(row, actual):
    assert row['suites'].keys() == actual['classes'].keys(), (row, actual)
    seen = {}
    def link(expected, observed):
        assert seen.setdefault(expected, observed) == observed and len(set(seen.values())) == len(seen), (seen, row)
    for key, own in actual['classes'].items():
        actual_class = row['suites'][key]
        link(own['identity'], actual_class['identity'])
        if key not in ('B', 'saved') or actual_class['fields'] is None:
            continue
        wanted, got = own['fields'], actual_class['fields']
        assert [k for k, _ in wanted] == [k for k, _ in got], (wanted, got)
        for (_, value), (_, reached) in zip(wanted, got):
            if not isinstance(value, dict):
                assert value == reached, (value, reached)
                continue
            assert value['kind'] == reached['kind'], (value, reached)
            link(value['identity'], reached['identity'])
            if value['kind'] == 'instance':
                link(value['class'], reached['class'])
                assert [list(x) for x in value['fields']] == reached['fields'], (value, reached)
    if actual['classes'].get('B', {}).get('fields'):
        assert row['suites']['B']['fields'] is not None, (row, actual)
    if actual['B_scalar'] is not None:
        assert row['globals']['B'] == actual['B_scalar'], (row, actual)
    if 'B' not in actual['classes']:
        assert all(not isinstance(cell, dict) or cell.get('name') != 'B' for cell in row['heap']), (row, actual)


def verify_run(key, row, actual):
    assert 'compiler' not in row, (key, row)
    ordinary = row['ordinary']
    assert ordinary == row['finite'], (key, row)
    assert row['globals'] == ordinary['globals'] and row['heap'] == ordinary['heap'], (key, row)
    assert row['suites'] == row['ordinarySuites'] == row['finiteSuites'], (key, row)
    fault = actual['fault']
    completions = DOC['ATTR']['BASE']['completions'](row)
    if fault is None:
        assert DOC['ATTR']['BASE']['normal'](row), (key, row)
    elif fault['text'] == '__build_class__ not found':
        assert all('missingBuildClass' in v for v in completions) and not actual['events'], (key, row)
    elif fault['type'] == 'NameError':
        assert all(f'nameError "{fault["name"]}"' in v for v in completions), (key, row)
    elif fault['type'] == 'AssertionError':
        assert all('assertionError' in v for v in completions), (key, row)
    elif key.startswith('init-arity/'):
        assert fault['type'] == 'TypeError' and all('positionalArity 2 1' in v for v in completions), (key, row)
    elif key.startswith('init-result/'):
        payload = re.compile(r'points :=\s*\[\s*' + r',\s*'.join(map(str, map(ord, fault['text']))) + r'\s*\]')
        assert fault['type'] == 'TypeError' and all(payload.search(v) for v in completions), (key, row)
    else:
        assert fault['type'] == 'TypeError' and all('notCallable' in v for v in completions), (key, row)
    entered = [e for e in actual['events'] if e['name'] == '__init__' and e['event'] == 'call']
    assert not any(e['name'] in ('__get__', '__set__', 'c') for e in actual['events']), (key, actual)
    # The already supported module-level b = B() has its own call
    # observation even when the default initializer enters no Python frame.
    receipts = row['receipts']
    if (key.startswith('alias-order/') or key.startswith(PIN + ':20/')) and not fault:
        assert row['suiteGuard'] is True and row['globals']['b']['live'], (key, row)
        *receipts, (callee, result) = receipts
        obj = row['globals']['b']
        assert callee == 'B' and f'identity := {{ address := {obj["instance"]} }}' in result, (key, row)
        assert obj['class'] == row['suites']['B']['identity'], (key, row)
    assert len(entered) == len(ordinary['entries']) == len(ordinary['resumes']) == len(receipts), (key, row)
    assert row['globals']['x'] == actual['counter'], (key, row)
    verify_namespaces(row, actual)
    if key.startswith('real-init/') and not fault:
        [(field, value)] = row['suites']['B']['fields']
        assert field == 'y' and value['fields'] == [['z', 6]], (key, row)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    recipes, _ = DOC['MODEL']['FIXED']['namespaces'](args.corpus)
    raw = (args.corpus / 'tests/python/programs' / PIN).read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    lines = raw.splitlines(keepends=True)
    sources, prefixes, incomplete = {}, {}, []
    for n in range(1, len(lines) + 1):
        key, prefix = f'{PIN}:{n}', b''.join(lines[:n])
        prefixes[key] = sha256(prefix).hexdigest()
        try:
            compile(prefix, key, 'exec', dont_inherit=True)
        except IndentationError:
            incomplete.append(key)
            continue
        sources[key] = prefix.decode()
    if not args.baseline:
        sources.update(CONTROLS)
    expected = {f'{key}/{mask}': oracle(source, f'{key}/{mask}', recipe)
                for key, source in sources.items() for mask, recipe in recipes.items()}
    DOC['model'].__globals__['LEAN'] = GETTER['LEAN'] if args.baseline else LEAN
    rows = DOC['model'](sources)
    if args.output:
        args.output.write_text(json.dumps({'prefixes': prefixes, 'incomplete': incomplete,
                                          'rows': rows, 'cpython': expected}, indent=2) + '\n')
    assert rows.keys() == expected.keys()
    for key, row in rows.items():
        site, mask = key.rsplit('/', 1)
        actual = expected[key]
        if site in CONTROLS:
            verify_run(key, row, actual)
            continue
        n = int(site.rsplit(':', 1)[1])
        if args.baseline and n < 10:
            assert 'compiler' not in row and not row['receipts'], (key, row)
            assert not row['ordinary']['entries'] and not row['ordinary']['resumes'], (key, row)
            if actual['fault'] is None:
                assert DOC['ATTR']['BASE']['normal'](row), (key, row)
            else:
                assert all('missingBuildClass' in v for v in DOC['ATTR']['BASE']['completions'](row)), (key, row)
        elif not args.baseline and n <= 20:
            verify_run(key, row, actual)
        elif not args.baseline:
            assert 'compiler' not in row and row['ordinary'] == row['finite'], (key, row)
            verify_namespaces(row, actual)
            if actual['fault'] is None:
                counter = 3 if n >= 23 else 2
                assert DOC['ATTR']['BASE']['normal'](row) and row['globals']['x'] == counter, (key, row)
                assert [callee for callee, _ in row['receipts']] == ['B', 'c'] + ['__get__'] * (counter - 1), (key, row)
            else:
                assert all('missingBuildClass' in v for v in DOC['ATTR']['BASE']['completions'](row)), (key, row)
                assert not row['receipts'], (key, row)
        else:
            diagnostic = 'moduleClassProfile "B"'
            assert diagnostic in row['compiler'], (key, row)
        if n >= 10 and mask.startswith('stock'):
            b = actual['classes']['B']
            assert b['fields'][0][0] == 'y' and b['fields'][0][1]['class'] == actual['classes']['A']['identity'], actual
            if n <= 20:
                assert b['fields'][0][1] == actual['own-at-suite-exit']['y'], actual
    print(f'{len(prefixes)} physical prefixes, {len(incomplete)} incomplete; '
          f'{0 if args.baseline else len(CONTROLS)*len(recipes)} controls')


if __name__ == '__main__':
    main()
