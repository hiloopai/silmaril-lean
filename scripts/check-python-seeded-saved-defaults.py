#!/usr/bin/env python3
"""Check the Seeded saved-integer flat discard boundary against Ordinary and CPython 3.13.5."""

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

    # Observe the completed slot vector in the body, without enabling result binding.
    body = ('marker = 0\ndef f(a, b=4, c=5):\n global marker\n'
            ' marker = a + b * 10 + c * 100\n')
    tail = '\nafter = 9\n'
    cases = {name: body + call + tail for name, call in {
        'omit_two': 'f(1)', 'omit_one': 'f(1, 0)', 'omit_none': 'f(1, 0, 8)',
        'few': 'f()', 'many': 'f(1, 2, 3, 4)',
        'operand_before_arity': 'f(1, 2, 3, missing)',
        'callee_before_operand': 'missing_callee(missing)',
        'argument_binding': 'x = f(1)', 'assert_destination': 'assert f(1)',
        'live_global_operand': 'x = 7\nf(x)',
        'non_int': 'f(True)',
        'over_bound': 'f(1, 2, 3, 4, 5, 6, 7, 8, 9, 10)',
        'alias_and_redefine': 'old = f\ndef f(a, b=8, c=9):\n global marker\n marker = marker * 1000 + a + b * 10 + c * 100\nold(1)\nf(2)',
        'non_callable': 'f = 8\nf(1)', 'non_callable_operand_error': 'f = 8\nf(missing)',
        'other_ledger': 'def f():\n global marker\n marker = 9\nf()',
    }.items()}
    effects = ('marker = 0\ndef second():\n global marker\n marker = marker * 10 + 2\n return 2\n'
               'def third():\n global marker\n marker = marker * 10 + 3\n return 3\n')
    conjunction = ('def f(a=1):\n global marker\n marker = 1\n'
                   ' assert a == 1 and second() == 2 and third() == 3\n')
    cases.update({
        'all_optional': 'def f(a=4, b=5, /):\n global marker\n marker = a * 10 + b\nf()' + tail,
        'entry': effects + conjunction + 'f()' + tail,
        'early_false': effects + conjunction + 'f(0)' + tail,
        'later_false': effects + conjunction.replace('second() == 2', 'second() == 0') + 'f()' + tail,
        'reached_error': effects.replace('return 2', 'return missing') + conjunction + 'f()' + tail,
        'skipped_error': effects.replace('return 2', 'return missing') + conjunction + 'f(0)' + tail,
        'reached_fault': ('def relay(v): return v\nx = relay(3 / 2)\n' + effects.replace('return 2', 'return x + 1')
                          + conjunction + 'f()' + tail),
        'live_later': effects + 'def replacement():\n global marker\n marker = marker * 10 + 9\n return 2\n'
                       + conjunction.replace('global marker', 'global marker, second')
                           .replace('marker = 1', 'marker = 1\n second = replacement') + 'f()' + tail,
        'one_past_eight': ('def f(a,b,c,d,e,g,h=4,i=5):\n global marker\n marker = i\n'
                           'f(1,2,3,4,5,6,7,8,9)' + tail),
        'heap_on_discard': ('def f(a=7):\n def inner(): return a\n return inner\n'
                            'f()' + tail),
        'nested_operand_refused': (body + 'def arg():\n global f, marker\n marker = 3\n f = 8\n return 1\n'
                                   'f(arg())' + tail),
    })
    replay = script('replay-python-legacy.py')
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))['emit']
    diagnostics = script('check-python-module-class.py')['LEAN']
    common = script('check-python-call-comparison.py')['LEAN'].split('private def observe')[0]
    common = common.replace('"after", "seen"].map', '"after", "seen", "f", "old"].map')
    summary = script('check-python-lazy-chain-message.py')['LEAN']
    snippets = []
    for index, (label, source) in enumerate(cases.items()):
        _, marker, code = emitter(ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def src{index}' + code.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval summarize "{label}" src{index}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + diagnostics + common + summary, snippets)
    stock_run = script('check-python-saved-positional-defaults.py')['stock']
    stock = {label: stock_run(source) for label, source in cases.items()}
    arity = {'few': 'positionalArity 1 0', 'many': 'positionalArity 3 4', 'one_past_eight': 'positionalArity 8 9'}
    refused = {'argument_binding', 'assert_destination', 'non_int', 'over_bound', 'nested_operand_refused'}
    def normalized(error):
        if isinstance(error, dict):
            assert error == {'kind': 'AssertionError', 'text': '', 'args': []}
            return ['AssertionError', '']
        return error

    for label, row in rows.items():
        expected = stock[label]
        assert len(row['entries']) == len(expected['entries']), (label, row, expected)
        if label in arity or label == 'non_callable':
            assert expected['error'][0] == 'TypeError' and expected['entries'] == [], (label, expected)
            assert row['error'].endswith('.RuntimeError.' + arity.get(label, 'notCallable')), (label, row)
        elif label == 'over_bound':
            assert expected['error'][0] == 'TypeError' and row['error'].endswith('.RuntimeError.positionalArity 3 10')
        elif label == 'reached_fault':
            assert expected['error'] == ['AssertionError', ''] and row['error'].endswith('.Fault.unsupportedFloatOperand)')
        else:
            assert normalized(row['error']) == expected['error'], (label, row, expected)
        bindings = expected['bindings'].copy()
        if label in ('reached_fault', 'argument_binding'):
            bindings['x'] = 'outside observations'
        assert row['bindings'] == bindings, (label, row, bindings)
        if label in refused:
            assert row['seeded_error'].endswith('.ModuleFailure.unsupported'), (label, row)
            assert row['seeded_bindings']['marker'] == (3 if label == 'nested_operand_refused' else 0), (label, row)
            assert row['seeded_bindings']['after'] is None and row['seeded_heap'] == [], (label, row)
            assert row['seeded_calls'] == ([['arg', True], ['f', False]] if label == 'nested_operand_refused'
                                           else [['f', False]]), (label, row)
            continue
        if label == 'reached_fault':
            assert '.directCallFault' in row['seeded_error'] and row['seeded_calls'] == [['relay', True]], (label, row)
        else:
            assert normalized(row['seeded_error']) == normalized(row['error']), (label, row)
            receipts = ([['old', True], ['f', True]] if label == 'alias_and_redefine' else
                        [[{'callee_before_operand': 'missing_callee'}.get(label, 'f'), row['error'] is None]])
            assert row['seeded_calls'] == receipts, (label, row)
        assert row['seeded_bindings'] == bindings and row['seeded_heap'] == row['heap'], (label, row)
    for label, marker in {'omit_two': 541, 'omit_one': 501, 'omit_none': 801, 'alias_and_redefine': 541982,
                          'entry': 123, 'early_false': 1, 'later_false': 12, 'reached_error': 12,
                          'skipped_error': 1, 'reached_fault': 12, 'live_later': 193, 'all_optional': 45}.items():
        assert rows[label]['seeded_bindings']['marker'] == marker, (label, rows[label])
    assert rows['heap_on_discard']['seeded_heap'] == [7, {'tuple': [0]}]
    cutoff, (heap, calls) = rows['entry']['seeded_zero']
    assert '.directCallFuelExhausted' in cutoff and heap == calls == 0
    args.output.write_text(json.dumps(dict(lean=rows, stock=stock), indent=2) + '\n')
    print(f'checked: {len(cases)} Seeded saved-default call, priority, and refusal controls')


if __name__ == '__main__':
    main()
