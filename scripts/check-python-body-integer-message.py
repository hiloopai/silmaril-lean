#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential check for lazy exact-integer messages in checked function bodies."""

import argparse
import ast
import json
from pathlib import Path
import runpy
import sys
from textwrap import indent

ROOT = Path(__file__).resolve().parent.parent
REPLAY = runpy.run_path(str(ROOT / 'scripts/replay-python-legacy.py'))
EMIT = runpy.run_path(str(ROOT / 'tools/python-source/source_ast.py'))['emit']
LEAN = r'''
private def audit (label : String) (source : Source.Module) : IO Unit := do
  let data := match compile source with
    | .error failure => Json.mkObj [("refusal", toJson (reprStr failure))]
    | .ok compiled =>
      let ordinary := ordinaryView compiled ["marker", "exercise", "tail"]
      let seeded := seededView compiled .empty
      Json.mkObj [("ordinary", ordinary), ("seeded", seeded)]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", data)]).compress)
'''


def fixture(test, message):
    body = f'marker = 7\noutside = marker == marker\ndef read():\n    return marker\nassert {test}, {message}\nmarker = 9\n'
    return 'def exercise():\n' + indent(body, '    ') + 'exercise()\ntail = 8\n'


def reference(label, source):
    space = {'__builtins__': {}}
    reached = []

    def trace(frame, event, value):
        if frame.f_code.co_filename == label and event == 'return' and frame.f_code.co_name == 'exercise':
            reached.append(frame.f_locals['marker'])
        return trace

    previous = sys.gettrace()
    sys.settrace(trace)
    try:
        exec(compile(source, label, 'exec', dont_inherit=True, optimize=0), space)
    except AssertionError as exc:
        outcome = ['assertion', list(exc.args)]
    except NameError as exc:
        outcome = ['name', exc.name]
    else:
        outcome = ['normal']
    finally:
        sys.settrace(previous)
    assert len(reached) == 1 and callable(space['exercise'])
    return [outcome, reached[0], space.get('tail')]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    cases = {
        'literal': ('False', '4', ['assertion', [4]], None),
        'local': ('False', 'marker', ['assertion', [7]], None),
        'add': ('False', 'marker + 5', ['assertion', [12]], None),
        'true_skips_message': ('True', 'missing', ['normal'], None),
        'true_three': ('True and marker == 7 and True', 'missing', ['normal'], None),
        'false_skips_later': ('False and later', 'marker + 5', ['assertion', [12]], None),
        'second_false': ('True and marker == 8 and later', 'marker', ['assertion', [7]], None),
        'third_false': ('True and marker == 7 and False', '12', ['assertion', [12]], None),
        'test_error': ('missing and later', 'message', ['name', 'missing'], None),
        'second_error': ('True and later', 'message', ['name', 'later'], None),
        'message_error': ('False and later', 'message', ['name', 'message'], None),
        'message_left_error': ('False', 'first + second', ['name', 'first'], None),
        'message_right_error': ('False', 'marker + second', ['name', 'second'], None),
        'wide_outside': ('False and True and True and True', '4', ['assertion', [4]], 'expressionShape'),
        'or_outside': ('False or True', '4', ['normal'], 'expressionShape'),
        'text_outside': ('False', "'message'", ['assertion', ['message']], 'bodyShape'),
        'bool_payload_fault': ('False', 'outside', ['assertion', [True]], 'runtime'),
    }
    probes = []
    rows = {}
    for label, (test, message, expected, _) in cases.items():
        source = fixture(test, message)
        actual = reference(label, source)
        assert actual == [expected, 9 if expected == ['normal'] else 7, 8 if expected == ['normal'] else None], actual
        rows[label] = {'cpython': actual}
        _, marker, code = EMIT(ast.parse(source), source).partition('public def pythonSource')
        assert marker
        probes.append(f'section\nopen Source\nprivate def src_{label}'
                      + code.replace(' : Module ', ' : Source.Module ', 1)
                      + f'\n#eval audit "{label}" src_{label}\nend\n')
    model = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + REPLAY['FIXED'] + LEAN, probes)
    for label, (_, _, expected, refusal) in cases.items():
        actual = model[label]
        rows[label]['model'] = actual
        if refusal and refusal != 'runtime':
            assert actual['refusal'].endswith(f'.{refusal}))'), actual
            continue
        assert 'refusal' not in actual, (label, actual)
        ordinary, seeded = actual['ordinary'], actual['seeded']
        for item in (ordinary, seeded):
            assert len(item['heap']) == 2 and item['heap'][0].endswith(f'.int {rows[label]["cpython"][1]}'), item
            assert item['heap'][1].endswith('.closureTupleData [{ address := 0 }]'), item
            globals_ = dict(item['globals'])
            assert 'function' in globals_['exercise'], item
            if expected == ['normal']:
                assert globals_['tail'].endswith('.int 8'), item
            else:
                assert globals_.get('tail') is None, item
        if refusal == 'runtime':
            assert '.executorFault' in ordinary['completion'] and '.unsupportedAssertionMessage' in ordinary['completion'], ordinary
            assert '.directCallFault' in seeded['completion'] and '.unsupportedAssertionMessage' in seeded['completion'], seeded
            assert seeded['calls'] == [], seeded
            continue
        assert len(seeded['calls']) == 1, seeded
        callee, (result, caught) = seeded['calls'][0]
        assert callee == 'exercise' and not caught, seeded
        for completion in [ordinary['completion'], seeded['completion'], result]:
            if expected[0] == 'normal':
                assert '.normal' in completion or completion.startswith('Except.ok'), completion
            elif expected[0] == 'name':
                assert f'.nameError "{expected[1]}"' in completion, completion
            else:
                assert '.assertionScalar' in completion and f'.int {expected[1][0]}' in completion, completion
    args.output.write_text(json.dumps(rows, indent=2) + '\n')
    print(f'{len(rows)} integer-message differential and refusal controls passed')


if __name__ == '__main__':
    main()
