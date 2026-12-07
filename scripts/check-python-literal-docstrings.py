#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check physical docstring prefixes with actual CPython namespace recipes."""

import argparse
import hashlib
import json
from pathlib import Path
import runpy
import sys
from types import FunctionType

ATTR = runpy.run_path(str(Path(__file__).with_name('check-python-function-attributes.py')))
MODEL = ATTR['PROXY']['CAPTURED']
GEN = MODEL['BASE']['GEN']
PINS = {
    'original/k-python/programs/testdocstring.py': '2f589ab2395870d6ad7a0f62ca861ad380f802edf405cb8782ed5e7e2095483a',
    'modified/k-python/testdocstring.py': '8398011706d0d3f8b500c96a3c0dcb7ee4af95feff2555447f464283c7288cce',
}
NAMES = ('__doc__', 'a', 'b', 'c', 'd', 'e', 'f', 'A', 'saved', 'marker')
NAMES_LEAN = json.dumps(NAMES)
LEAN = ATTR['LEAN'].replace('private def observe (tag mask', '''private def docValue : Core.Closure.Value → Json
  | .text value => toJson (String.ofList (value.points.map (Char.ofNat ∘ UInt32.toNat)))
  | .none => Json.null
  | value => toJson (reprStr value)
private def docViews (heap : Core.Closure.Heap) (get : String → Option Core.Closure.Value) : Json :=
  Json.mkObj (''' + NAMES_LEAN + '''.filterMap fun name => do
    let value ← get name
    let found := if name == "__doc__" then some value else
      match value with
      | .function _ | .linkedClass _ => (LiteralDoc.readObject heap value).toOption
      | _ => none
    return (name, docValue (← found)))
private def observe (tag mask''').replace(
    '("proxyKeys",', '''("docs", docViews reached.heap
        (Seeded.generatorGlobals reached.residual { context with heap := reached.heap })),
      ("proxyKeys",''').replace(
    'private def observe (tag mask : String) (source : Source.Module) : IO Unit := do\n  let data := match',
    'private def observeData (tag mask : String) (source : Source.Module) : Json :=\n  match').replace(
    '  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)\n', '')
# The seven observations share one source term and one replay envelope per prefix.
LEAN += '''
private def observeRecipes (tag : String) (source : Source.Module) : IO Unit := do
  let recipes := ["true_empty", "legacy_builtin", "legacy_preamble", "stock_builtin",
    "stock_preamble", "stock_helpers_builtin", "stock_helpers_preamble"]
  let data := toJson (recipes.map fun mask => (mask, observeData tag mask source))
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''
CONTROLS = {
    'unicode': '"π \\U0001f40d"\nassert __doc__ == "π 🐍"\n',
    'alias-rebind': 'def f(): "first"\nsaved = f\ndef f(): "second"\nassert saved.__doc__ == "first"\nassert f.__doc__ == "second"\n',
    'class-alias': 'class A: "class"\nsaved = A\nA = 7\nassert saved.__doc__ == "class"\n',
    'empty-doc': 'def f(): ""\nassert f.__doc__ == ""\n',
    'undefined-receiver': 'assert f.__doc__ is None\n',
    'missing-module-doc': 'assert __doc__ is None\n',
    'incorrect-doc': 'def f(): "first"\nassert f.__doc__ == "other"\nmarker = 99\n',
    'inert-bytes': 'def f(): b"x"\nassert f.__doc__ is None\n',
    'folded-not-doc': 'def f(): "x" + "y"\nassert f.__doc__ is None\n',
    'actual-call': 'def f():\n "not the return"\n return 5\nassert f.__doc__ == "not the return"\nf()\n',
    'bound-call-cutoff': 'def f():\n "not the return"\n return 5\nassert f.__doc__ == "not the return"\nmarker = f()\n',
    'later-text-cutoff': 'def f():\n marker = 1\n "not the first expression"\nassert f.__doc__ is None\n',
}


def oracle(source, label, initial):
    env = dict(initial, __builtins__=dict(initial['__builtins__']))
    code = compile(source, label, 'exec', dont_inherit=True)
    calls, lines = [], []

    def trace(frame, event, value):
        if frame.f_code.co_filename == label:
            if frame.f_code is code and event == 'line':
                lines.append(frame.f_lineno)
            elif frame.f_code is not code and event == 'call':
                calls.append(frame.f_code.co_name)
        return trace

    error = None
    sys.settrace(trace)
    try:
        exec(code, env)
    except Exception as caught:
        error = caught
    finally:
        sys.settrace(None)
    docs = {}
    if '__doc__' in env:
        docs['__doc__'] = env['__doc__']
    for name in NAMES:
        value = env.get(name)
        if type(value) is FunctionType or type(value) is type:
            docs[name] = value.__doc__
    if label.startswith('alias-rebind/'):
        assert env['saved'] is not env['f']
    return {'fault': type(error).__name__ if error else None, 'name': getattr(error, 'name', None),
            'message': str(error) if error else None, 'calls': calls, 'lines': lines, 'docs': docs,
            'marker': env.get('marker')}


def verify(tag, row, actual):
    case = tag.split('/')[0]
    if case == 'later-text-cutoff':
        assert actual['fault'] is None and 'bodyShape' in row['compiler'], (tag, row)
        assert actual['docs'] == {'f': None} and not actual['calls'], actual
        return
    assert 'compiler' not in row, (tag, row)
    if case == 'bound-call-cutoff':
        assert actual['fault'] is None and actual['marker'] == 5 and actual['calls'] == ['f'], (tag, actual)
        assert row['docs'] == actual['docs'] and row['ordinary'] == row['finite'], (tag, row)
        assert row['ordinary']['resumes'] == [5] and row['ordinary']['globals']['marker'] == 5, (tag, row)
        assert row['globals']['marker'] is None and 'ModuleFailure.unsupported' in row['seeded'], (tag, row)
        return
    MODEL['agree'](row)
    assert row['docs'] == actual['docs'], (tag, actual, row)
    assert row['globals']['marker'] == actual['marker'], (tag, actual, row)
    completions = ATTR['BASE']['completions'](row)
    if actual['fault'] is None:
        assert ATTR['BASE']['normal'](row), (tag, row)
    elif actual['message'] == '__build_class__ not found':
        assert all('missingBuildClass' in v for v in completions), (tag, row)
    elif actual['fault'] == 'NameError':
        assert all(f'nameError "{actual["name"]}"' in v for v in completions), (tag, row)
    elif actual['fault'] == 'AssertionError':
        assert all('assertionError' in v for v in completions), (tag, row)
    else:
        raise AssertionError((tag, actual))
    entered = [n for n in actual['calls'] if n != 'A']  # suite publication is not a function call
    assert len(row['ordinary']['entries']) == len(row['ordinary']['resumes']) == len(entered), (tag, row)
    if case == 'actual-call':
        assert entered == ['f'] and row['ordinary']['resumes'] == [5] and len(row['receipts']) == 1, (tag, row)
    else:
        assert not entered and not row['receipts'], (tag, row)
    if case == 'alias-rebind':
        slots = [row['globals'][n]['attributes'] for n in ('saved', 'f')]
        assert slots[0] != slots[1] and all(slot is not None for slot in slots), (tag, row)


def model(sources):
    gen = GEN
    snippets = []
    for i, (tag, source) in enumerate(sources.items()):
        snippet = gen['snippet'](i, tag, 'true_empty', source)
        snippets.append(snippet.replace(f'#eval observe "{tag}" "true_empty"', f'#eval observeRecipes "{tag}"'))
    batches = (gen['R']['run_batch'](MODEL['FIXED']['ROOT'], gen['R']['PREAMBLE'] + LEAN, snippets[start:start+12])
               for start in range(0, len(snippets), 12))
    return {f'{key}/{mask}': row for batch in batches for key, values in batch.items() for mask, row in values}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    spaces, _ = MODEL['FIXED']['namespaces'](args.corpus)
    hashes, sources, incomplete = {}, {}, []
    for pin, digest in PINS.items():
        raw = (args.corpus / 'tests/python/programs' / pin).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest
        lines = raw.splitlines(keepends=True)
        for n in range(1, len(lines)+1):
            prefix = b''.join(lines[:n]); key = f'{pin}:{n}'
            hashes[key] = hashlib.sha256(prefix).hexdigest()
            try:
                compile(prefix, key, 'exec', dont_inherit=True)
            except IndentationError:
                incomplete.append(key)
                continue
            sources[key] = prefix.decode('utf8')
    sources.update(CONTROLS)
    expected = {f'{key}/{mask}': oracle(source, f'{key}/{mask}', seed)
                for key, source in sources.items() for mask, seed in spaces.items()}
    rows = model(sources)
    if args.output:
        args.output.write_text(json.dumps({'prefixes': hashes, 'incomplete': incomplete,
                                          'rows': rows, 'cpython': expected}, indent=2) + '\n')
    assert rows.keys() == expected.keys()
    for key, actual in expected.items():
        verify(key, rows[key], actual)
    print(f'{len(hashes)} pinned physical prefixes; {len(incomplete)} incomplete; {len(CONTROLS)*len(spaces)} controls')


if __name__ == '__main__':
    main()
