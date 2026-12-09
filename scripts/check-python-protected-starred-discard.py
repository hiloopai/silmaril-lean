#!/usr/bin/env python3
"""Check protected discarded starred calls against CPython 3.13.5."""

import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]

    def script(name):
        return runpy.run_path(str(repo / 'scripts' / name))

    peer = script('check-python-starred-list-assertion.py')
    raw = (args.corpus / peer['PIN']).read_bytes()
    hashes = {**peer['HASHES'], 12: '00390282c2ac025716d7521c7facd66d68515c653785b1038266bc97f589d11b'}
    prefixes = {n: b''.join(raw.splitlines(keepends=True)[:n]) for n in hashes}
    assert raw == prefixes[19]
    assert {n: hashlib.sha256(v).hexdigest() for n, v in prefixes.items()} == hashes
    selected = ast.parse(prefixes[11]).body[-1]
    assert isinstance(selected, ast.Try) and not selected.orelse and not selected.finalbody
    call = selected.body[0].value
    assert isinstance(call, ast.Call) and isinstance(call.func, ast.Name) and call.func.id == 'a'
    (spread,) = call.args
    assert not call.keywords and isinstance(spread, ast.Starred) and isinstance(spread.value, ast.Constant)
    assert type(spread.value.value) is int and spread.value.value == 5
    (handler,) = selected.handlers
    assert isinstance(handler.type, ast.Name) and handler.type.id == 'TypeError' and handler.name is None
    # Each case specifies explicitly which exception-class names are in scope.
    cases = {f'pin_{n}_{mode}': (source.decode(), mode)
             for n, source in prefixes.items() for mode in ('stock', 'empty')}
    body = 'marker=0\ndef original(a):\n global marker\n marker=a\nf=original\n'
    tail = 'try:\n marker=7\n f(*z)\n after=9\nexcept TypeError:\n x=marker\n'
    cases.update({name: (src, 'stock') for name, src in {
        'scalar': body + 'z=5\n' + tail,
        'bool_nomatch': body + 'z=False\nTypeError=ValueError\n' + tail,
        'none_reraise': body + 'z=None\n' + tail.replace(' x=marker', ' x=marker\n raise'),
        'live_handler_alias': body + 'z=5\n' + tail.replace(' marker=7', ' marker=7\n TypeError=Exception'),
        'invalid_filter': body + 'z=5\n' + tail.replace(' marker=7', ' marker=7\n TypeError=8'),
        'first_matching': body + 'z=5\n' + tail.replace('except TypeError:', 'except NameError:\n x=10\nexcept Exception:'),
        'successful_list': body + 'z=[1]\nw=z\nw[0]=8\n' + tail + 'else:\n seen=11\n',
        'list_arity': body + 'z=[1,2]\n' + tail,
        'list_bad_callee': body + 'f=8\nz=[1]\n' + tail,
        'missing_callee': body + tail.replace(' f(*z)', ' absent(*z)'),
        'missing_spread_before_dispatch': body + 'f=8\n' + tail,
        'literal_pre_entry': body + tail.replace('*z', '*5'),
        'literal_missing_handler': body + tail.replace('*z', '*5').replace('except TypeError:', 'except Absent:'),
        'bare_unbound_filter': body + tail.replace('*z', '*5').replace('except TypeError:', 'except:'),
        'aliased_redefinition': body + 'def original(a): return 0\nz=5\n' + tail,
        'live_replacement': body + 'def original(a): return 0\nf=original\nz=None\n' + tail.replace(' x=marker', ' raise'),
        'refused_saved': 'marker=0\ndef f(a=4): pass\nz=5\n' + tail,
        'refused_collector': 'marker=0\ndef f(*args): return args\nz=5\n' + tail,
        'refused_scalar_receiver': 'marker=0\nf=8\nz=5\n' + tail + 'finally:\n seen=11\n',
        'refused_tuple': body + 'z=(1,)\n' + tail,
        'refused_large_list': body + 'z=[1,2,3,4,5,6,7,8,9]\n' + tail,
        'refused_receiver': body + 'f=8\nz=5\n' + tail,
        'refused_target_payload': body + 'z=5\n' + tail.replace('except TypeError:', 'except TypeError as err:'),
        'syntax_mixed': body + 'z=[1]\n' + tail.replace('*z', '1,*z'),
        'syntax_multiple': body + 'z=[1]\n' + tail.replace('*z', '*z,*z'),
        'syntax_computed': body + 'z=[1]\n' + tail.replace('*z', '*make()'),
        'syntax_binding': body + 'z=[1]\n' + tail.replace(' f(*z)', ' seen=f(*z)'),
    }.items()})
    cases['unreached_filter'] = (body + 'z=[8]\n' + tail, 'empty')
    cases['caught_body_error'] = (body + 'def f(a):\n global marker\n marker=a\n return missing\nz=[8]\n' +
                                  tail.replace('except TypeError:', 'except NameError:'), 'stock')
    replay = script('replay-python-legacy.py')
    emit = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))['emit']
    common = script('check-python-call-comparison.py')['LEAN'].split('private def observe')[0]
    diagnostics = script('check-python-module-class.py')['LEAN']
    summary = script('check-python-lazy-chain-message.py')['LEAN']
    summary = summary.replace('(source : Source.Module) : IO Unit', '(mode : String) (source : Source.Module) : IO Unit')
    summary = summary.replace('      let (events, state)', '''      let space : Core.Module.SeededCall.Namespace := if mode == "stock" then
        ⟨[], [("TypeError", .exceptionClass .typeError), ("NameError", .exceptionClass .nameError),
          ("ValueError", .exceptionClass .valueError), ("Exception", .exceptionClass .exception)]⟩ else .empty
      let (events, state)''').replace('Seeded.callbackSession .empty .empty', 'Seeded.callbackSession space .empty')
    summary = summary.replace('let seeded := Seeded.run .empty', 'let seeded := Seeded.run space')
    snippets = []
    for i, (label, (source, mode)) in enumerate(cases.items()):
        _, marker, code = emit(ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{i}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarize "{label}" "{mode}" src{i}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + diagnostics + common + summary, snippets)
    observed = {}
    for label, (source, mode) in cases.items():
        env = {'__builtins__': ({k.__name__: k for k in (TypeError, NameError, Exception, ValueError)} if mode == 'stock' else {})}
        code = compile(source, label, 'exec', optimize=0)
        entries, exceptions = [], []

        def trace(frame, event, detail):
            if frame.f_code.co_filename == label:
                if event == 'call' and frame.f_code is not code:
                    entries.append([frame.f_code.co_name, dict(frame.f_locals)])
                if event == 'exception':
                    kind, exc, _ = detail
                    exceptions.append([frame.f_lineno, kind.__name__, str(exc), list(exc.args)])
            return trace

        sys.settrace(trace)
        try:
            exec(code, env)
        except Exception as exc:
            error = [type(exc).__name__, str(exc)]
        else:
            error = None
        finally:
            sys.settrace(None)
        expected = {key: env.get(key) for key in ('x', 'h', 'c', 'marker', 'after', 'seen')}
        observed[label] = dict(error=error, entries=entries, exceptions=exceptions, bindings=expected)
        row = rows[label]
        if label.startswith('syntax_'):
            assert row['rejected'].endswith('.statementProfile))'), (label, row)
            continue
        prior = [['a', True]] if label.startswith('pin_') and not label.startswith('pin_4_') else []
        assert row['seeded_calls'] == prior and row['seeded_heap'] == row['heap'], (label, row)
        seeded_refusal = label.startswith('refused_') or label in (
            'successful_list', 'list_arity', 'list_bad_callee', 'unreached_filter', 'caught_body_error')
        if seeded_refusal:
            assert row['seeded_error'].endswith('.ModuleFailure.unsupported'), (label, row)
            assert row['seeded_bindings']['x'] is None, (label, row)
            assert row['seeded_bindings']['after'] is None and row['seeded_bindings']['seen'] is None, (label, row)
            if not label.startswith('pin_'):
                assert row['seeded_bindings']['marker'] == 7, (label, row)
        else:
            assert row['seeded_error'] == row['error'] and row['seeded_bindings'] == row['bindings'], (label, row)
        if label.startswith('refused_') and label not in ('refused_saved', 'refused_collector'):
            assert row['error'].endswith('.Completion.scalarProfile') and not row['entries'], (label, row)
            assert row['bindings']['marker'] == 7 and row['bindings']['x'] is None, (label, row)
            continue
        assert len(row['entries']) == len(entries) and row['bindings'] == expected, (label, row, observed[label])
        if label in ('bool_nomatch', 'none_reraise', 'invalid_filter', 'live_replacement'):
            assert error[0] == 'TypeError' and not entries
            kind = 'invalidHandlerClass' if label == 'invalid_filter' else 'starredArgumentNotIterable'
            assert '.RuntimeError.' + kind in row['error'], (label, row)
            if label != 'invalid_filter':
                assert ('key := 1' if label == 'live_replacement' else 'key := 0') in row['error'], (label, row)
                assert ('Value.bool false' if label == 'bool_nomatch' else 'Value.none') in row['error'], (label, row)
        else:
            assert row['error'] == error, (label, row, observed[label])
    assert observed['pin_11_stock']['exceptions'] == [[8, 'TypeError', 'a() argument after * must be an iterable, not int',
                                                       ['a() argument after * must be an iterable, not int']]]
    assert rows['pin_11_stock']['bindings']['x'] == 3 and rows['pin_19_stock']['bindings']['x'] == 4
    assert rows['successful_list']['bindings'] == dict(x=None, h=None, c=None, marker=8, after=9, seen=11)
    assert rows['caught_body_error']['bindings']['x'] == 8
    args.output.write_text(json.dumps(dict(prefixes=hashes, lean=rows, stock=observed), indent=2) + '\n')
    print(f'checked: {len(cases)} protected starred discard differential, refusal and exact-prefix controls')


if __name__ == '__main__':
    main()
