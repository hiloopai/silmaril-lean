#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential for a fixed-base local class protected by a function try suite."""
import argparse
import ast
import builtins
import hashlib
import json
from pathlib import Path
import runpy
import sys
import textwrap

PIN = '46ffb1ae3bcd58b53251700d16e72a2f4b36afa0c84be5ce569909918ffcefae'
PREFIX = 'add279943022ac4faf3516208cbaea280282e35c71acfebbdf62de0f84d29ab2'
NAMES = ['A', 'Base', 'destination', 'second', 'alias', 'marker']
PAIRS = [('destination', 'alias'), ('destination', 'second'), ('destination', 'Base')]
LEAN = r'''
private def localClassView (table : Core.Closure.Executor.CodeTable) (heap : Heap)
    (lookup : String → Option Value) (names : List String) (error : Json) : Json :=
  let observed := snapshot table heap lookup names error
  let simplify (name : String) : Json := match lookup name with
    | some (.int n) => toJson n
    | some (.linkedClass cls) =>
      let base := cls.base.bind fun ident => match heap.lookup ident with
        | some (some (.linkedClass parent)) => some parent.name
        | _ => none
      Json.mkObj [("name", toJson cls.name), ("module", toJson (text cls.moduleName)),
        ("base", toJson (base.getD "object")), ("fields", (observed.getObjVal? "bindings" >>= (·.getObjVal? name)
          >>= (·.getObjVal? "fields")).toOption.getD Json.null)]
    | _ => Json.null
  let same first second : Option Bool := do
    let .linkedClass a ← lookup first | none
    let .linkedClass b ← lookup second | none
    return a.identity == b.identity
  Json.mkObj [("cells", toJson heap.next), ("error", error),
    ("bindings", Json.mkObj (names.map fun name => (name, simplify name))),
    ("same", toJson [same "destination" "alias", same "destination" "second", same "destination" "Base"])]

private def protectedLocal (label mode : String) (source : Source.Module) (names : List String) : IO Unit := do
  let result ← match compile source with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let base : Namespace := ⟨[], [("object", .stockObjectClass), ("type", .stockTypeClass),
        ("int", .builtin .int), ("float", .builtin .float), ("bool", .builtin .bool),
        ("NameError", .exceptionClass .nameError), ("TypeError", .exceptionClass .typeError),
        ("AssertionError", .exceptionClass .assertionError), ("Exception", .exceptionClass .exception)]⟩
      let stock := Seeded.linkedClassSeed base (Core.Text.ofString "__main__")
      let space := if mode == "missing" then { stock with builtins := base.builtins }
        else if mode == "noncallable" then { stock with builtins := ("__build_class__", .int 0) :: base.builtins }
        else stock
      let (_, state) := Run.runPrefix compiled.table 4096
        (.ready (Seeded.callbackSession space .empty) compiled.instructions)
      let .finished reached completion := state | throw (IO.userError (label ++ ": unsettled"))
      let error := match completion with
        | .normal => Json.null
        | .raised value => runtimeView value
        | .assertionError => errorView (.empty .assertionError)
        | other => toJson (reprStr other)
      let ordinary := localClassView compiled.table reached.heap reached.globals names error
      let seeded := Seeded.run space compiled
      let error := match seeded.completion with
        | .ok () => Json.null
        | .error (.raised (.runtime value)) => runtimeView value
        | .error (.raised value) => value.handlerInstance?.elim (toJson (reprStr value)) errorView
        | .error other => toJson (reprStr other)
      let observation := localClassView compiled.table seeded.heap
        (fun name => (seeded.residual.lookupGlobal name).bind Seeded.ordinaryValue?) names error
      pure (Json.mkObj [("ordinary", ordinary), ("seeded", observation)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", result)]).compress)
'''


def stock(source, mode):
    table = dict(vars(builtins))
    if mode == 'missing':
        del table['__build_class__']
    elif mode == 'noncallable':
        table['__build_class__'] = 0
    space = {'__name__': '__main__', '__builtins__': table}
    error = None
    try:
        exec(compile(source, '<protected local class>', 'exec'), space)
    except (AssertionError, NameError, TypeError) as exc:
        error = [type(exc).__name__, str(exc)]

    def view(value):
        if type(value) is type:
            fields = {name: item for name, item in vars(value).items() if not name.startswith('__')}
            return dict(name=value.__name__, module=value.__module__, base=value.__base__.__name__, fields=fields)
        return value if type(value) is int else None

    def same(first, second):
        one, two = space.get(first), space.get(second)
        return one is two if type(one) is type and type(two) is type else None

    return dict(error=error, bindings={name: view(space.get(name)) for name in NAMES},
                same=[same(*pair) for pair in PAIRS])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    raw = (args.corpus / 'tests/python/programs/original/k-python/programs/testclasses5.py').read_bytes()
    prefix = b''.join(raw.splitlines(keepends=True)[:5])
    assert hashlib.sha256(raw).hexdigest() == PIN
    assert hashlib.sha256(prefix).hexdigest() == PREFIX
    exact = raw.decode('ascii')
    first = prefix.decode('ascii')
    assert ast.parse(exact).body[0].body[0].body[0].lineno == 3
    assert stock(exact, 'stock')['error'] is None
    ok = '''
        A = 99
        class Base: pass
        live = Base
        BaseAlias = live
        live = 0
        def build():
            global destination, marker
            A = 5
            try:
                class A(BaseAlias):
                    x = 3
                    y = x
                saved = A
            except Exception:
                raise
            else:
                markerLocal = 12
            destination = saved
            marker = markerLocal
        build()
        alias = destination
        build()
        second = destination
    '''
    fail = '''
        A = 99
        destination = 42
        def build():
            global destination, marker
            A = 5
            marker = 7
            try:
                class A(object):
                    x = 3
                    y = missing
                assert False
            except NameError:
                assert A == 5
                A = 9
            else:
                assert False
            destination = A
        build()
    '''
    unbound = '''
        A = 99
        def build():
            global marker
            try:
                class A(missing): pass
            except NameError:
                recovered = A
            except Exception:
                assert False
            marker = recovered
        build()
    '''
    captures = '''
        A = 99
        def build():
            global destination, marker
            value = 21
            try:
                class A:
                    x = value
            except NameError:
                raise
            def following(): return 6
            result = following()
            marker = result
            destination = A
        build()
    '''
    outer = '''
        destination = 42
        def child():
            global marker
            marker = 7
            try:
                class A(missing): pass
            except TypeError:
                pass
        def outer():
            global destination
            try:
                child()
                assert False
            except NameError:
                seen = 5
            destination = seen
        outer()
    '''
    cases = {
        'unchanged_pin': (exact, 'localModulesRequired'),
        'exact_helper_prefix': (first, 0),
        'unstarred_control_executes_assertion': (first.replace('class A(* t)', 'class A') + 'helper()\n', (1, 'ordinary')),
        'fixed_base_live_alias_and_fresh_result': (ok, 3),
        'capture_read_and_next_linked_child': (captures, 2),
        'outer_protected_call_receives_exact_error': (outer, 0),
        'failure_preserves_local_and_module_and_earlier_effect': (fail, 0),
        'missing_base_before_body': (fail.replace('A(object)', 'A(missing_base)').replace(
            'assert A == 5\n                A = 9', 'raise'), 0),
        'unmatched_base_failure': (fail.replace('A(object)', 'A(missing_base)').replace('except NameError:', 'except TypeError:'), 0),
        'reraise_exact_body_failure': (fail.replace('assert A == 5\n                A = 9', 'raise'), 0),
        'failed_new_destination_stays_unbound': (unbound, (0, 'unbound')),
        'handler_failure_not_retested': (fail.replace('assert A == 5\n                A = 9',
            'assert False, "from handler"\n            except AssertionError:\n                pass'), 0),
        'else_failure_not_caught': (fail.replace('y = missing', 'y = 4').replace('                assert False\n            except',
            '                pass\n            except').replace('except NameError:', 'except AssertionError:').replace(
            'else:\n                assert False', 'else:\n                assert False, "from else"'), 1),
        'suffix_failure_keeps_published_local': (fail.replace('y = missing', 'y = 4').replace('except NameError:',
            'except AssertionError:').replace('assert A == 5\n                A = 9', 'saved = A\n                A = saved'), 1),
        'body_error_precedes_scalar_metaclass_failure': ('B = 1\n' + textwrap.dedent(fail).replace('A(object)', 'A(B)'), 0),
        'scalar_metaclass_failure_after_body': ('B = 1\n' + textwrap.dedent(fail).replace('A(object)', 'A(B)').replace(
            'y = missing', 'y = 4').replace('except NameError:', 'except TypeError:'), 0),
        'native_base_refusal_bypasses_handler': (fail.replace('A(object)', 'A(int)').replace('y = missing', 'y = 4').replace(
            'except NameError:', 'except Exception:'), 'fault'),
        'missing_builder_before_base': (fail.replace('A(object)', 'A(missing_base)').replace(
            'assert A == 5\n                A = 9', 'raise'), (0, 'missing')),
        'noncallable_builder_reads_base_first': (fail.replace('A(object)', 'A(missing_base)').replace(
            'assert A == 5\n                A = 9', 'raise'), (0, 'noncallable')),
        'starred_control_links': (first.replace('* t', '*items', 1).replace('class A(* t)', 'class A(*items)'), 0),
        'multiple_native_bases_not_layout_error_in_lean': (first.replace('class A(* t)', 'class A(int, float)'),
                                                           'protectedClassBaseProfile'),
        'call_base_refused': (fail.replace('A(object)', 'A(factory())'), 'protectedClassBaseProfile'),
        'method_refused': (fail.replace('y = missing', 'def method(self): pass'), 'bodyShape'),
        'effectful_body_refused': (fail.replace('x = 3', 'effect()'), 'bodyShape'),
        'captured_destination_refused': (captures.replace('following(): return 6', 'following(): return A'), 'bodyShape'),
        'keyword_refused': (fail.replace('A(object)', 'A(metaclass=type)'), 'bodyShape'),
        'handler_target_refused': (fail.replace('except NameError:', 'except NameError as exc:'), 'bodyShape'),
        'finally_refused': (fail.replace('            destination = A', '            finally: pass\n            destination = A'), 'bodyShape'),
        'nonleading_class_refused': (fail.replace('            try:\n', '            try:\n                flag = 1\n'), 'bodyShape'),
    }
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    stock_rows, snippets = {}, []
    for index, (label, (source, mode)) in enumerate(cases.items()):
        source = textwrap.dedent(source)
        environment = mode[1] if isinstance(mode, tuple) and mode[1] in ('missing', 'noncallable') else 'stock'
        stock_rows[label] = stock(source, environment)
        _, marker, tail = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        names = emitter['lean_list'](map(emitter['quote'], NAMES))
        snippets.append(f'section\nopen Source\nprivate def local_{index}' +
                        tail.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval protectedLocal "{label}" "{environment}" local_{index} {names}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + LEAN, snippets)
    assert rows.keys() == cases.keys()
    for label, row in rows.items():
        _, profile = cases[label]
        if profile == 'fault':
            for runner in ('ordinary', 'seeded'):
                assert row[runner]['cells'] == 0 and 'unsupportedClass' in row[runner]['error'], (label, row)
                assert row[runner]['bindings']['marker'] == 7 and row[runner]['bindings']['destination'] == 42
        elif isinstance(profile, str):
            assert profile in row.get('rejected', ''), (label, row, profile)
        else:
            cells, variant = profile if isinstance(profile, tuple) else (profile, '')
            for runner in (('ordinary',) if variant == 'ordinary' else ('ordinary', 'seeded')):
                actual = dict(row[runner])
                assert actual.pop('cells') == cells, (label, runner, row)
                if variant == 'unbound':
                    assert stock_rows[label]['error'][0] == 'UnboundLocalError' and 'unboundLocal' in actual['error'], (label, row)
                    actual['error'] = stock_rows[label]['error']
                assert actual == stock_rows[label], (label, runner, actual, stock_rows[label])
    for label, source in (
        ('generic_local_class_refused', fail.replace('class A(object)', 'class A[T](object)')),
        ('generic_function_refused', fail.replace('def build():', 'def build[T]() :')),
    ):
        source = textwrap.dedent(source)
        stock_rows[label] = stock(source, 'stock')
        try:
            emitter['emit'](ast.parse(source), source)
        except emitter['UnsupportedSyntax'] as exc:
            rows[label] = {'intake_refusal': str(exc)}
        else:
            raise AssertionError(f'{label}: erased unsupported type parameters')
    args.output.write_text(json.dumps(dict(stock=stock_rows, lean=rows, pin_sha256=PIN, prefix_sha256=PREFIX),
                                      indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} protected local class comparisons and refusals')


if __name__ == '__main__':
    main()
