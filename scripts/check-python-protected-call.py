#!/usr/bin/env python3
"""Compare the checked leading nullary call in a function try suite with CPython."""
import argparse
import ast
import builtins
import hashlib
import json
from pathlib import Path
import runpy
import sys

PINS = {
    5: '46ffb1ae3bcd58b53251700d16e72a2f4b36afa0c84be5ce569909918ffcefae',
    6: 'b5410c9e8894dbd9d30d0d2d4e59a362ad7ae75845f34ea760e42ee722f1ad1d',
}
NAMES = ['marker', 'destination']


def stock(source):
    env = {'__name__': '__main__', '__builtins__': dict(vars(builtins))}
    error = None
    try:
        exec(compile(source, '<protected call>', 'exec'), env)
    except (AssertionError, NameError, TypeError) as exc:
        error = [type(exc).__name__, str(exc)]
    return {'bindings': {name: env.get(name) for name in NAMES}, 'error': error}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    root = args.corpus / 'tests/python/programs/original/k-python/programs'
    source = {}
    for number, digest in PINS.items():
        raw = (root / f'testclasses{number}.py').read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest
        source[number] = raw.decode('ascii')
    first = ast.parse(source[6]).body[0]
    assert isinstance(first, ast.FunctionDef) and first.end_lineno == 5
    helper, until_import, until_call = (''.join(source[6].splitlines(keepends=True)[:n]) for n in (5, 7, 9))
    assert stock(source[5])['error'] is None
    assert stock(source[6])['error'] == ['AssertionError', '']
    route = '''class C:
 def __init__(self):
  global marker
  assert self.__class__ is Alias
  marker = 9
Alias = C
C = 4
'''
    reached_error = route.replace('  marker = 9', '  marker = 9\n  bad = 0\n  bad()')
    live_filter = '''Catch = 0
def f():
 global Catch, marker
 Catch = TypeError
 marker = 8
 bad = 0
 bad()
'''
    cases = {
        'unchanged_5': (source[5], 'localModulesRequired'),
        'unchanged_6': (source[6], 'localModulesRequired'),
        'unchanged_6_through_definition': (helper, ''),
        'unchanged_6_through_import': (until_import, 'localModulesRequired'),
        'unchanged_6_through_first_call': (until_call, 'localModulesRequired'),
        'exact_helper_catches_pre_entry_type_error': (helper + 'helper(0)\nmarker = 7\n', ''),
        'exact_helper_does_not_catch_success_assertion': (helper + 'destination = 3\nhelper(object)\nmarker = 7\n', ''),
        'exact_helper_class_alias_enters_init': (helper + route + 'helper(Alias)\n', ''),
        'exact_helper_preserves_effects_on_failed_init': (helper + reached_error + 'helper(Alias)\ndestination = 3\n', ''),
        'not_caught_initializer_assertion': (helper + route.replace(' is Alias', ' is object') + 'helper(Alias)\n', ''),
        'reraise_exact_initializer_return_error': (helper.replace('except TypeError: pass', 'except TypeError: raise') +
            route.replace('  marker = 9', '  marker = 9\n  return 4') +
            'destination = 3\nhelper(Alias)\ndestination = 8\n', ''),
        'live_callee_rebound_before_argument': (helper + route + 'Alias = 0\nhelper(Alias)\nmarker = 7\n', ''),
        'live_exception_filter_after_callee_write': (helper.replace('except TypeError', 'except Catch') + live_filter +
                                                      'helper(f)\ndestination = 3\n', ''),
        'missing_callee_before_suffix': (helper.replace('    t()', '    missing()') + 'helper(0)\n', ''),
        'else_not_reached_after_caught_error': (helper.replace('    assert False\n', '').replace(
            '  except TypeError: pass\n', '  except TypeError: pass\n  else: assert False\n') + 'helper(0)\n', ''),
        'else_failure_not_caught': (helper.replace('    assert False\n', '').replace(
            '  except TypeError: pass\n', '  except AssertionError: pass\n  else: assert False\n') + 'helper(object)\n', ''),
        'handler_failure_not_retested': (helper.replace('except TypeError: pass', 'except TypeError: assert False\n'
            '  except AssertionError: pass') + 'helper(0)\n', ''),
        'unsupported_native_allocation_not_caught': (helper + 'class C(int): pass\nhelper(C)\n', 'fault'),
        'second_protected_call_refused': (helper.replace('    assert False', '    t()'), 'bodyShape'),
        'protected_arguments_refused': (helper.replace('    t()', '    t(1)'), 'bodyShape'),
        'protected_finally_refused': (helper + '  finally: pass\n', 'bodyShape'),
    }
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    snippets, expected, stock_rows = [], {}, {}
    for index, (label, (text, profile)) in enumerate(cases.items()):
        stock_rows[label] = stock(text)
        expected[label] = profile or stock_rows[label]
        _, marker, tail = emitter['emit'](ast.parse(text), text).partition('public def pythonSource')
        assert marker
        names = emitter['lean_list'](map(emitter['quote'], NAMES))
        snippets.append(f'section\nopen Source\nprivate def protected_{index}' +
                        tail.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval compareClass "{label}" "stock" protected_{index} {names}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common, snippets)
    assert rows.keys() == expected.keys()
    for label, row in rows.items():
        value = expected[label]
        if value == 'fault':
            assert stock_rows[label]['error'] == ['AssertionError', '']
            assert all('unsupportedClass' in row[runner]['error'] and row[runner]['bindings'] == stock_rows[label]['bindings']
                       for runner in ('ordinary', 'seeded')), (label, row)
        elif isinstance(value, str):
            assert value in row.get('rejected', ''), (label, row, value)
        else:
            for runner in ('ordinary', 'seeded'):
                assert {key: row[runner][key] for key in value} == value, (label, row, value)
    args.output.write_text(json.dumps({'stock': stock_rows, 'lean': rows}, indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} protected call, legacy cutoff, and refusal comparisons')


if __name__ == '__main__':
    main()
