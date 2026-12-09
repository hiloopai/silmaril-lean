#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check a captured top-level factory, ordered unpack and shared cell calls."""

import argparse
import ast
from hashlib import sha256
import json
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
PAIR = runpy.run_path(str(ROOT / 'scripts/check-python-closure-pair-unpack.py'))
PEER = PAIR['PEER']
REPLAY = PEER['REPLAY']
MASKS = ('true_empty', 'legacy_builtin', 'legacy_preamble', 'stock_builtin', 'stock_preamble',
         'stock_helpers_builtin', 'stock_helpers_preamble')


def replace_once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def harness():
    # Use the exact supplemental seed definitions and initial dictionary,
    # without the observation-only success/fault summaries in replay.
    exact = REPLAY['SUPPLEMENTAL'].split('private def result', 1)[0]
    exact = exact[exact.index('private def stock'):]
    text = PEER['LEAN'].replace('private def supplied', exact + '\nprivate def supplied', 1)
    text = replace_once(text, '''      let (_, heap) := Core.Closure.Heap.empty.allocate (.int 37)
      let space := supplied profile
      let initial := State.ready (Seeded.callbackSession space heap) compiled.instructions''', '''      let captured := profile.startsWith "stock"
      let placement := if profile.endsWith "preamble" then Seeded.SeedPlacement.preamble else .builtin
      let space := if profile.startsWith "stock_helpers" then withHelpers placement
        else if captured then stock placement
        else if profile.startsWith "legacy" then Seeded.legacySeed placement else .empty
      let key name : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)
      let (address, heap) := if captured then Core.Closure.Heap.empty.allocate
        (Core.Closure.namespaceDictionaryData [(key "__name__", .atom (.text (Core.Text.ofString "builtins"))),
          (key "__build_class__", .buildClass)]) else (⟨0⟩, Core.Closure.Heap.empty)
      let object : Core.Module.Dictionary.Object := ⟨address.address⟩
      let owner := if captured then some object else none
      let context : Seeded.CallContext := { heap, table := compiled.table, fuel := 512, frameBuiltins := owner }
      let initial := State.ready (Seeded.moduleSession space context) compiled.instructions''')
    text = replace_once(text, 'let run := Seeded.run space compiled heap (if profile == "cutoff" then 2 else 512)',
                        '''let run := if captured then Seeded.runWithFrameBuiltins space compiled heap object 512
        else Seeded.run space compiled heap 512''')
    return text


def control_sources(base):
    unpack = 'inc, dec = f(0)\n'
    marked = base.replace('def f(x):\n', 'def f(x):\n    global marker\n    marker = x\n', 1)
    return {
        'return-order': base.replace('return inc, dec', 'return dec, inc') + unpack +
                        '___assertEqual(inc(), -1)\n___assertEqual(dec(), 0)\n',
        'duplicate-target': base + 'inc, inc = f(0)\n___assertEqual(inc(), -1)\n',
        'factory-alias': base + 'g = f\nf = 5\ninc, dec = g(-3)\n___assertEqual(inc(), -2)\n',
        'short-unpack': 'inc = 7\n' + marked + '[inc] = f(5)\ntail = 1\n',
        'long-unpack': 'inc = 7\ndec = 8\n' + marked + 'inc, dec, h = f(5)\ntail = 1\n',
        'fault-before-unpack': marked.replace('    return inc, dec', '    assert missing\n    return inc, dec') +
                               'inc, dec = f(4)\ntail = 1\n',
        'ambient-not-captured': marked.replace('    return inc, dec', '    assert len\n    return inc, dec') +
                                'inc, dec = f(4)\ntail = 1\n',
        'global-first': 'marker = 0\n' + marked.replace('    marker = x', '    marker = x\n    assert marker') +
                         'inc, dec = f(4)\ntail = 1\n',
        'factory-rebound': base + 'f = 9\ninc, dec = f(0)\ntail = 1\n',
    }


def model(sources):
    snippets = []
    for i, (key, source) in enumerate(sources.items()):
        _, marker, code = PEER['PEER']['EMIT'](ast.parse(source), source).partition('public def pythonSource')
        assert marker, key
        mask = key.rsplit('/', 1)[1]
        snippets.append(f'section\nopen Source\nprivate def p{i}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{key}" "{mask}" p{i}\nend\n')
    results = {}
    for i in range(0, len(snippets), 28):
        results.update(REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + harness(), snippets[i:i+28]))
    return results


def oracle(key, source, helpers):
    mask = key.rsplit('/', 1)[1]
    captured = mask.startswith('stock')
    frame = {'__build_class__': __build_class__, '__name__': 'builtins'} if captured else {}
    if mask.startswith('legacy'):
        frame['AssertionError'] = AssertionError
    env = {'__builtins__': frame}
    if mask.endswith('preamble'):
        env.update(helpers)
    elif mask == 'legacy_builtin':
        frame.update(helpers)
    code = compile(source, key, 'exec', dont_inherit=True)
    calls, returns, tuples, deliveries, helper_actuals = [], [], [], [], []
    error = None

    def trace(frame, event, value):
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        if event == 'call' and frame.f_code is helpers['___assertEqual'].__code__:
            helper_actuals.append([frame.f_locals['self'], frame.f_locals['other']])
        if frame.f_code.co_filename == key and frame.f_code is not code:
            name = frame.f_code.co_name
            if event == 'call':
                calls.append(name)
            elif event == 'return' and type(value) is int:
                returns.append([name, value])
            elif event == 'return' and type(value) is tuple:
                tuples.append(value)
        return trace

    saved = sys.gettrace()
    try:
        sys.settrace(trace)
        exec(code, env)
    except Exception as exc:
        error = dict(kind=type(exc).__name__, name=getattr(exc, 'name', None), text=str(exc))
    finally:
        sys.settrace(saved)
    identity = None
    a, b = (env.get(n) for n in ('inc', 'dec'))
    if tuples and callable(a) and callable(b):
        first, second = tuples[-1]
        cell = a.__closure__[0]
        identity = [a is first, b is second, a is not b, cell is b.__closure__[0], cell.cell_contents]
    return dict(error=error, calls=calls, returns=returns, identity=identity, deliveries=deliveries,
                helper_actuals=helper_actuals, values={n: env.get(n) for n in ('inc', 'dec', 'h', 'marker', 'tail')
                if not callable(env.get(n))})


def verify(key, row, actual, baseline=False):
    tag, mask = key.rsplit('/', 1)
    captured = mask.startswith('stock')
    n = int(tag.split(':')[-1]) if tag.startswith('pin:') else None
    assert 'compiler' not in row, (key, row)
    assert row['ordinary'] == row['finite'] and row['prefix_parity'], (key, row)
    state, receipts = row['ordinary'], row['receipts']
    if baseline and captured and n is not None and n >= 12:
        assert row['seeded'].endswith('.unsupported)') and receipts == [], (key, row)
        assert row['globals']['inc'] is None and row['globals']['dec'] is None, (key, row)
        return
    error = actual['error']
    if error is None:
        assert row['seeded'] == 'Except.ok ()' and state['completion'].endswith('.normal'), (key, row)
    else:
        token = {'NameError': f'nameError "{error["name"]}"', 'ValueError': 'valueError',
                 'TypeError': 'notCallable'}[error['kind']]
        assert token in row['seeded'] and token in state['completion'], (key, row, actual)
    assert row['heap'] == state['heap'] and row['globals'] == state['globals'], (key, row)
    assert len(state['enters']) == len(actual['calls']), (key, row, actual)
    real = [entry for entry in receipts if entry[0] != '___assertEqual']
    if tag == 'factory-rebound':
        # The unselected, pre-existing descriptor route reports its failed
        # attempt. This is not a Python frame entry or a factory receipt.
        assert real[0][0] == 'f' and 'notCallable' in real[0][1] and len(real) == 1, (key, row)
        real = []
    def called_as(name):
        if tag == 'factory-alias' and name == 'f':
            return 'g'
        if tag == 'return-order' and name in ('inc', 'dec'):
            return 'dec' if name == 'inc' else 'inc'
        if tag == 'duplicate-target' and name == 'dec':
            return 'inc'
        return name
    expected = [called_as(name) for name in actual['calls']]
    assert [call[0] for call in real] == expected, (key, row, actual)
    assert len([call for call in receipts if call[0] == '___assertEqual']) == len(actual['helper_actuals']), (key, row, actual)
    result = [[call, int(observed.split('.Value.int ')[1].rstrip(')').lstrip('('))]
              for call, observed, _ in real if '.Value.int ' in observed]
    # The function code name is independent of the name used to call it.
    if tag == 'return-order':
        result = [['dec' if name == 'inc' else 'inc', value] for name, value in result]
    elif tag == 'duplicate-target':
        result = [['dec', value] for _, value in result]
    assert result == actual['returns'], (key, row, actual)
    if actual['identity'] is not None:
        identity = actual['identity']
        assert identity[:4] == [True, True, True, True], (key, actual)
        start = int(captured)
        cell = f'Silmaril.Languages.Python.Core.Closure.Value.closureTupleData [{{ address := {start} }}]'
        assert row['heap']['cells'][start:] == [identity[-1], cell, cell], (key, row, actual)
        for j, name in enumerate(('inc', 'dec'), start=1):
            desc = row['globals'][name]['descriptor']
            assert f'captures := #v[{{ address := {start} }}]' in desc, (key, row)
            addr = start + (3-j if tag == 'return-order' else j)
            assert f'closureTuple := some {{ address := {addr} }}' in desc, (key, row)
        assert row['globals']['inc']['code'] != row['globals']['dec']['code'], (key, row)
    for name, value in actual['values'].items():
        assert row['globals'][name] == value, (key, row, actual)
    if n is not None and n >= 12:
        assert '.functionTuple' in receipts[0][1], (key, row)
        assert len(actual['deliveries']) == (1 if error else 0), (key, actual)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--baseline', action='store_true')
    args = parser.parse_args()
    raw = (args.corpus / PAIR['PIN']).read_bytes()
    assert sha256(raw).hexdigest() == PAIR['DIGEST']
    lines = raw.splitlines(keepends=True)
    sources, prefixes, incomplete = {}, {}, []
    for n in range(1, len(lines) + 1):
        name, data = f'pin:{n}', b''.join(lines[:n])
        prefixes[name] = sha256(data).hexdigest()
        try:
            compile(data, name, 'exec', dont_inherit=True)
        except IndentationError:
            incomplete.append(name)
        else:
            sources.update({f'{name}/{mask}': data.decode() for mask in MASKS})
    if not args.baseline:
        sources.update({f'{label}/stock_preamble': text for label, text in control_sources(b''.join(lines[:10]).decode()).items()})
    helpers = runpy.run_path(str(ROOT / 'scripts/check-python-dictionary-callback.py'))['helpers'](args.corpus)
    actual = {key: oracle(key, source, helpers) for key, source in sources.items()}
    rows = model(sources)
    args.output.write_text(json.dumps(dict(rows=rows, cpython=actual, prefixes=prefixes, incomplete=incomplete), indent=2) + '\n')
    assert rows.keys() == actual.keys()
    for key in rows:
        verify(key, rows[key], actual[key], args.baseline)
    print(f'{len(prefixes)} physical prefixes ({len(incomplete)} incomplete), {len(rows)} matched rows')


if __name__ == '__main__':
    main()
