#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check one live starred operand in a protected local class against CPython 3.13.5."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys
import textwrap

PIN = '46ffb1ae3bcd58b53251700d16e72a2f4b36afa0c84be5ce569909918ffcefae'
PREFIXES = {
    5: 'add279943022ac4faf3516208cbaea280282e35c71acfebbdf62de0f84d29ab2',
    7: '45f9c9b987b78f73b63bdfcd167d55b0cde2803387fc8dd8623a2e2c50f25b1f',
    9: 'f6b196338df06e21cc76c56317b95c852a352e86de9672a9a763b16d72a6d0bc',
    10: '1925aff47a2710c18466233bc4ff764c5cbd468a063b2341c9488ace2cbea4ae',
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]
    local = runpy.run_path(str(repo / 'scripts/check-python-protected-local-class.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    rest = runpy.run_path(str(repo / 'scripts/check-python-rest-positional.py'))
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    raw = (args.corpus / 'tests/python/programs/original/k-python/programs/testclasses5.py').read_bytes()
    assert hashlib.sha256(raw).hexdigest() == PIN
    exact = raw.decode('ascii')
    prefixes = {n: ''.join(exact.splitlines(keepends=True)[:n]) for n in PREFIXES}
    for end, text in prefixes.items():
        assert hashlib.sha256(text.encode('ascii')).hexdigest() == PREFIXES[end]
    module_tree = ast.parse(exact)
    assert module_tree.body[0].end_lineno == 5 and module_tree.body[1].lineno == 7
    assert module_tree.body[2].lineno == 9 and module_tree.body[3].lineno == 10

    build = textwrap.dedent('''
        A = 99
        destination = 42
        def make():
            global destination, marker
            A = 17
            marker = 7
            try:
                class A(*items):
                    x = 3
                    y = x
                saved = A
            except TypeError:
                assert A == 17
                saved = A
            else:
                pass
            destination = saved
        make()
    ''')
    # Only the frozen contiguous prefixes below are legacy staging results.
    # Invoking the helper without the intervening import is an independent control.
    helper = prefixes[5]
    pack = 'def pack(*values): return values\n'
    def with_items(args, body=build, prefix=''):
        return prefix + pack + f'items = pack({args})\n' + body
    reraise = build.replace('        saved = A\n    else:', '        raise\n    else:')
    body_priority = reraise.replace('y = x', 'y = x\n            z = body_missing')
    distinct_metaclasses = '''class Meta(type): pass
class Other(type): pass
class Left(metaclass=Meta): pass
class Right(metaclass=Other): pass
'''
    cases = {
        'exact_helper': (helper, '', 'both'),
        'exact_import': (prefixes[7], 'localModulesRequired', 'both'),
        'exact_first_call': (prefixes[9], 'localModulesRequired', 'both'),
        'exact_qualified_argument': (prefixes[10], 'localModulesRequired', 'both'),
        'exact_full': (exact, 'localModulesRequired', 'both'),
        'helper_empty_reaches_assert': (helper + 'helper()\n', '', 'ordinary'),
        'helper_scalar_catches_metaclass_error': (helper + 'helper(7)\n', '', 'ordinary'),
        'helper_two_scalars_do_not_fabricate_conflict': (helper + 'helper(7, 8)\n', 'unsupportedClass', 'ordinary'),
        'helper_stock_layout_conflict_is_caught': (helper + 'helper(int, float)\n', '', 'ordinary'),
        'helper_reverse_layout_conflict_is_caught': (helper + 'helper(float, int)\n', '', 'ordinary'),
        'layout_conflict_preserves_old_local': (with_items('int, float'), '', 'ordinary'),
        'layout_conflict_exact_reraise': (with_items('int, float', reraise), '', 'ordinary'),
        'layout_conflict_reverse_exact_reraise': (with_items('float, int', reraise), '', 'ordinary'),
        'aliased_native_tokens_not_spelling': (with_items('saved_left, saved_right', reraise,
            'saved_left = int\nsaved_right = float\nint = object\nfloat = object\n'), '', 'ordinary'),
        'layout_conflict_reads_live_filter': (with_items('int, float', build, 'TypeError = NameError\n'), '', 'ordinary'),
        'body_name_error_precedes_layout': (with_items('int, float', body_priority), '', 'ordinary'),
        'body_name_error_precedes_unmodeled_duplicate': (with_items('int, int', body_priority), '', 'ordinary'),
        'missing_builder_precedes_layout': (with_items('int, float', body_priority), '', 'ordinary_missing'),
        'noncallable_builder_precedes_layout': (with_items('int, float',
            build.replace('y = x', 'y = body_missing')), '', 'ordinary_noncallable'),
        'layout_duplicate_mro_refused': (with_items('int, int'), 'unsupportedClass', 'ordinary'),
        'layout_rebound_compatible_refused': (with_items('float, int', build, 'int = object\n'), 'unsupportedClass', 'ordinary'),
        'layout_ineligible_native_refused': (with_items('bool, float'), 'unsupportedClass', 'ordinary'),
        'layout_wider_conflict_refused': (with_items('int, float, object'), 'unsupportedClass', 'ordinary'),
        'layout_metaclass_not_inferred_from_values': (with_items('Left, Right', body_priority,
            distinct_metaclasses), 'unsupportedClass', 'ordinary'),
        'explicit_layout_metaclass_refused': (with_items('int, float',
            build.replace('A(*items)', 'A(*items, metaclass=type)')), 'bodyShape', 'ordinary'),
        'single_class_base_still_publishes': (with_items('object'), '', 'ordinary'),
        'live_tuple_alias_not_rebound_original': ('items = ()\nheld = items\nitems = 4\n' + build.replace('*items', '*held') +
            'alias = destination\nmake()\nsecond = destination\n', '', 'both'),
        'reached_empty_tuple_binds_local': ('items = ()\n' + build, '', 'both'),
        'singleton_integer_member_is_not_noniterable_operand': ('items = (4,)\n' + build, '', 'both'),
        'reraise_exact_scalar_metaclass_error': ('items = (4,)\n' + build.replace('        assert A == 17\n        saved = A',
            '        raise'), '', 'both'),
        'body_error_beats_member_rejection': ('items = (4,)\n' + build.replace('y = x', 'y = missing_body'), '', 'both'),
        'noniterable_before_body': ('items = 4\n' + build.replace('y = x', 'y = missing_body').replace(
            '        assert A == 17\n        saved = A', '        raise'), '', 'both'),
        'missing_operand_before_body': (build.replace('y = x', 'y = missing_body'), '', 'both'),
        'missing_builder_before_operand': (build, '', 'missing'),
        'noncallable_builder_reads_operand': (build, '', 'noncallable'),
        'noncallable_builder_still_expands': ('items = 4\n' + build.replace('        assert A == 17\n        saved = A',
            '        raise'), '', 'noncallable'),
        'wider_tuple_is_fault_not_handler': ('items = (4, 5)\n' + build.replace('y = x', 'y = missing_body'),
            'unsupportedClass', 'both'),
        'general_list_iterable_is_fault': ('items = []\n' + build, 'unsupportedClass', 'both'),
        'mixed_header_refused': ('items = ()\n' + build.replace('A(*items)', 'A(object, *items)'),
            'protectedClassBaseProfile', 'both'),
        'second_expansion_refused': ('items = ()\n' + build.replace('A(*items)', 'A(*items, *items)'),
            'protectedClassBaseProfile', 'both'),
        'computed_operand_refused': (build.replace('A(*items)', 'A(*factory())'), 'protectedClassBaseProfile', 'both'),
        'inline_tuple_display_refused': (build.replace('A(*items)', 'A(*(4,))'), 'protectedClassBaseProfile', 'both'),
        'implicit_constant_refused': (build.replace('A(*items)', 'A(*__debug__)'), 'protectedClassBaseProfile', 'both'),
        'explicit_native_layout_bounds_unchanged': (build.replace('A(*items)', 'A(int, float)'),
            'protectedClassBaseProfile', 'both'),
    }
    stock, snippets = {}, []
    for index, (label, (source, _, profile)) in enumerate(cases.items()):
        mode = profile.removeprefix('ordinary_')
        environment = mode if mode in ('missing', 'noncallable') else 'stock'
        stock[label] = local['stock'](source, environment)
        _, marker, tail = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        names = emitter['lean_list'](map(emitter['quote'], local['NAMES']))
        snippets.append(f'section\nopen Source\nprivate def star_{index}' +
                        tail.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval protectedLocal "{label}" "{environment}" star_{index} {names}\nend\n')
    identity = '''def keep(*items):
 try:
  class A(*items): pass
 except: pass
 return items
destination = keep(4)
shared = destination
second = keep(4)
'''
    label = 'collector_tuple_identity_survives_expansion'
    stock[label] = rest['observe'](identity)
    _, marker, tail = emitter['emit'](ast.parse(identity), identity).partition('public def pythonSource')
    assert marker
    snippets.append('section\nopen Source\nprivate def star_identity' +
                    tail.replace(' : Module ', ' : Source.Module ', 1) +
                    f'\n#eval restCheck "{label}" star_identity\nend\n')
    for label in ('helper_stock_layout_conflict_is_caught', 'helper_reverse_layout_conflict_is_caught'):
        assert stock[label]['error'] is None, stock[label]
    for label in ('layout_duplicate_mro_refused', 'layout_ineligible_native_refused', 'layout_wider_conflict_refused'):
        assert stock[label]['error'] is None and stock[label]['bindings']['destination'] == 17, stock[label]
    assert stock['layout_rebound_compatible_refused']['bindings']['destination']['base'] == 'float'
    stock_metaclass_error = stock['layout_metaclass_not_inferred_from_values']['error']
    assert stock_metaclass_error[0] == 'TypeError' and stock_metaclass_error[1].startswith('metaclass conflict:')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + local['LEAN'] + rest['LEAN'], snippets)
    assert rows.keys() == stock.keys()
    for label, row in rows.items():
        if label == 'collector_tuple_identity_survives_expansion':
            assert stock[label]['same_shared'] is True and stock[label]['same_second'] is False
            assert row == dict(stock[label], cells=2), row
            continue
        _, expected, profile = cases[label]
        if expected and not expected.startswith('unsupported'):
            assert expected in row.get('rejected', ''), (label, row, expected)
            assert stock[label]['error'] is None or label not in ('exact_import', 'exact_full', 'exact_first_call')
            continue
        for runner in (('ordinary',) if profile.startswith('ordinary') else ('ordinary', 'seeded')):
            observed = dict(row[runner])
            cells = observed.pop('cells')
            if expected:
                assert expected in observed['error'], (label, runner, row)
                assert observed['bindings']['A'] == stock[label]['bindings']['A'], (label, runner, row)
                if label.endswith('is_fault') or label == 'wider_tuple_is_fault_not_handler':
                    assert observed['bindings']['marker'] == 7 and observed['bindings']['destination'] == 42
                if label == 'helper_two_scalars_do_not_fabricate_conflict' or label.startswith('layout_'):
                    assert cells == (5 if label == 'layout_metaclass_not_inferred_from_values' else 1), (label, row)
                if label.startswith('layout_'):
                    assert observed['bindings']['marker'] == 7 and observed['bindings']['destination'] == 42, row
            else:
                assert observed == stock[label], (label, runner, observed, stock[label])
                if label == 'exact_helper':
                    assert cells == 0
                if label == 'single_class_base_still_publishes':
                    assert cells == 2 and observed['bindings']['destination']['base'] == 'object', row
                if label.startswith(('helper_stock_layout', 'helper_reverse_layout', 'layout_conflict',
                                     'aliased_native', 'body_name_error_', 'missing_builder_precedes_layout',
                                     'noncallable_builder_precedes_layout')):
                    assert cells == 1, (label, row)
                if label.startswith(('layout_conflict_exact', 'layout_conflict_reverse', 'aliased_native')):
                    assert observed['error'] == ['TypeError', 'multiple bases have instance lay-out conflict'], row
                if label == 'live_tuple_alias_not_rebound_original':
                    assert observed['same'][:2] == [False, True] and cells == 2, (runner, row)
    args.output.write_text(json.dumps(dict(stock=stock, lean=rows, pin_sha256=PIN,
        prefix_hashes=PREFIXES),
        indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} starred header, native layout, exact prefix, priority and refusal comparisons')


if __name__ == '__main__':
    main()
