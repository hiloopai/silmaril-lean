#!/usr/bin/env python3
"""Differential and refusal checks for the Ordinary protected keyword slice."""

import argparse
import ast
import json
from pathlib import Path
import runpy
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]

    def script(name):
        return runpy.run_path(str(repo / 'scripts' / name))

    base = 'marker=0\ndef f():\n global marker\n marker=99\n'
    suite = 'try:\n marker=7\n f(x=5)\n after=9\nexcept TypeError:\n h=marker\n'
    cases = {
        'caught': base + suite,
        'live': base + 'actual=0\n' + suite.replace(' marker=7', ' actual=5\n marker=7').replace('x=5)', 'x=actual)'),
        'seeded_nonint': base + 'actual=False\n' + suite.replace('x=5)', 'x=actual)'),
        'seeded_seed_only_actual': base + suite.replace('x=5)', 'x=ord)'),
        'seeded_only_callee_missing_actual': base + suite.replace('f(x=5)', 'ord(x=missing)'),
        'alias_rethrow': base + 'old=f\ndef f(x): pass\n' + suite.replace(' f(', ' old(').replace(' h=marker', ' raise'),
        'selected_rebound': base + 'def f(x): pass\n' + suite,
        'local_not_formal': 'def f():\n x=0\n' + suite,
        'nonmatching_filter': base + suite.replace(' marker=7', ' TypeError=ValueError\n marker=7'),
        'invalid_filter': base + suite.replace(' marker=7', ' TypeError=6\n marker=7'),
        'missing_filter': base + suite.replace('except TypeError:', 'except Absent:'),
        'first_matching': base + suite.replace('except TypeError:', 'except NameError:\n h=1\nexcept Exception:'),
        'missing_callee': base + suite.replace('f(x=5)', 'absent(x=missing)'),
        'missing_actual': base + suite.replace('x=5)', 'x=missing)'),
        'missing_actual_before_nonfunction': base + 'f=8\n' + suite.replace('x=5)', 'x=missing)'),
        'nonfunction': base + 'f=8\n' + suite,
        'keyword_only_default': 'def f(*,x=5):\n assert x==5\n' + suite,
        'positional_collector': 'def f(*items): pass\n' + suite,
        'saved_default': 'def f(x=5): pass\n' + suite,
        'bound_target_payload': base + suite.replace('except TypeError:', 'except TypeError as err:'),
        'syntax_two_keywords': base + suite.replace('x=5)', 'x=5, y=6)'),
        'syntax_positional_and_keyword': base + suite.replace('f(x=5)', 'f(1,x=5)'),
        'syntax_expansion': base + suite.replace('f(x=5)', 'f(**{"x": 5})'),
        'syntax_iterable_expansion': base + suite.replace('f(x=5)', 'f(*[], x=5)'),
        'syntax_nested_actual': base + 'def arg():\n global x\n x=8\n return 5\n' + suite.replace('x=5)', 'x=arg())'),
        'syntax_destination': base + suite.replace(' f(x=5)', ' seen=f(x=5)'),
        'syntax_unprotected': base + 'f(x=5)\n',
        'syntax_handler_body': base + 'try:\n raise TypeError\nexcept TypeError:\n f(x=5)\n',
    }
    replay = script('replay-python-legacy.py')
    emit = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))['emit']
    common = script('check-python-call-comparison.py')['LEAN'].split('private def observe')[0]
    diagnostics = script('check-python-module-class.py')['LEAN']
    summary = script('check-python-lazy-chain-message.py')['LEAN']
    summary = summary.replace('      let (events, state)', '''      let space : Core.Module.SeededCall.Namespace := ⟨[],
        [("TypeError", .exceptionClass .typeError), ("NameError", .exceptionClass .nameError),
         ("ValueError", .exceptionClass .valueError), ("Exception", .exceptionClass .exception),
         ("ord", .builtin .ord)]⟩
      let (events, state)''').replace('Seeded.callbackSession .empty .empty', 'Seeded.callbackSession space .empty')
    summary = summary.replace('let seeded := Seeded.run .empty', 'let seeded := Seeded.run space')
    snippets = []
    for index, (label, source) in enumerate(cases.items()):
        _, marker, code = emit(ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarize "{label}" src{index}\nend\n')
    model = replay['run_batch'](repo, replay['PREAMBLE'] + diagnostics + common + summary, snippets)
    peers = {}
    for label, source in cases.items():
        env = {'__builtins__': {kind.__name__: kind for kind in (TypeError, NameError, ValueError, Exception, ord)}}
        code = compile(source, label, 'exec', optimize=0)
        events = []

        def trace(frame, event, payload):
            if frame.f_code.co_filename == label and event == 'call' and frame.f_code is not code:
                events.append(['entry', frame.f_code.co_name])
            if frame.f_code.co_filename == label and event == 'exception':
                kind, exc, _ = payload
                events.append(['error', frame.f_lineno, kind.__name__, str(exc)])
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
        seen = {k: env.get(k) for k in ('x', 'h', 'c', 'marker', 'after', 'seen')}
        peers[label] = dict(error=error, events=events, bindings=seen)
        row = model[label]
        if label.startswith('syntax_'):
            assert 'rejected' in row, (label, row)
            continue
        assert row['seeded_calls'] == [] and row['entries'] == [] and row['heap'] == row['seeded_heap'] == [], (label, row)
        if label in ('selected_rebound', 'nonfunction', 'keyword_only_default', 'positional_collector',
                     'saved_default', 'bound_target_payload'):
            assert row['error'].endswith('.Completion.scalarProfile') and row['bindings']['h'] is None, (label, row)
            assert row['seeded_error'].endswith('.ModuleFailure.unsupported') and row['seeded_bindings']['h'] is None, (label, row)
            assert row['seeded_bindings']['marker'] == 7 and row['seeded_bindings']['after'] is None, (label, row)
            continue
        if label == 'seeded_only_callee_missing_actual':
            assert row['seeded_error'] == error == ['NameError', "name 'missing' is not defined"], (label, row)
            assert row['error'] == ['NameError', "name 'ord' is not defined"], (label, row)
            continue
        if label.startswith('seeded_'):
            assert error is None and seen['h'] == 7, (label, row)
            assert row['error'] == (['NameError', "name 'ord' is not defined"] if label.endswith('only_actual') else None)
            assert row['seeded_error'].endswith('.ModuleFailure.unsupported') and row['seeded_bindings']['h'] is None, (label, row)
            continue
        assert row['seeded_error'] == row['error'] and row['seeded_bindings'] == row['bindings'], (label, row)
        assert row['bindings'] == seen and not any(event[0] == 'entry' for event in events), (label, row)
        if label in ('alias_rethrow', 'nonmatching_filter'):
            assert error == ['TypeError', "f() got an unexpected keyword argument 'x'"], (label, error)
            assert '.RuntimeError.unexpectedKeyword' in row['error'] and 'key := 0' in row['error'] and '"x"' in row['error'], (label, row)
        elif label == 'invalid_filter':
            assert error[0] == 'TypeError' and row['error'].endswith('.RuntimeError.invalidHandlerClass'), (label, row)
        else:
            assert row['error'] == error, (label, row)
    assert peers['syntax_nested_actual']['bindings']['x'] == 8
    assert peers['keyword_only_default']['events'][0] == ['entry', 'f']
    try:
        compile(base + suite.replace('x=5)', 'x=5, x=6)'), '<duplicate>', 'exec')
    except SyntaxError as error:
        assert 'keyword argument repeated' in str(error)
    else:
        raise AssertionError('CPython admitted duplicate literal keywords')
    args.output.write_text(json.dumps(dict(lean=model, stock=peers), indent=2) + '\n')
    print(f'checked: {len(cases)} protected keyword differential, priority and refusal controls')


if __name__ == '__main__':
    main()
