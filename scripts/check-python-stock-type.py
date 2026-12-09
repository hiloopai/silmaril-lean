#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare checked stock type calls with CPython 3.13.5."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

PIN = 'original/lambda-py/python-reference/multiple-inheritance/test_mro_disagreement_type.py'
DIGEST = 'df39d426bda4c9c57846f384249dd2258aa0e4aa02244a3739f7b6d6373b26a0'
NAMES = ['A', 'B', 'C', 'GridLayout', 'HorizontalGrid', 'VerticalGrid', 'HVGrid', 'VHGrid', 'alias', 'after']

LEAN = r'''
open Core.Closure (ClassIdentity Heap RuntimeError ExceptionInstance Value)
open Core.Module.SeededCall (Namespace)

private def text (value : Core.Text) : String :=
  String.ofList (value.points.map fun p => Char.ofNat p.toNat)

private def errorView (value : ExceptionInstance) : Json :=
  let kind := match value.classify with
    | .assertionError => "AssertionError"
    | .nameError => "NameError"
    | .typeError => "TypeError"
    | .valueError => "ValueError"
    | kind => reprStr kind
  toJson (kind, (value.stockStr?.map text).getD "<unrepresented>")

private def runtimeView (error : RuntimeError) : Json :=
  error.handlerInstance?.elim (toJson (reprStr error)) errorView

private def snapshot (heap : Heap) (lookup : String → Option Value) (names : List String) (error : Json) : Json :=
  let identity : ClassIdentity → Json
    | .object => toJson "object"
    | .type => toJson "type"
    | .int => toJson "int"
    | .list => toJson "list"
    | .str => toJson "str"
    | .linked id => toJson id.address
  let binding : Option Value → Json
    | some (.int n) => toJson n
    | some .stockObjectClass => toJson "exact object class"
    | some (.linkedClass cls) =>
      let legacyBase := cls.base.elim ClassIdentity.object ClassIdentity.linked
      let bases := cls.hierarchy.elim [legacyBase] (·.bases)
      let best := cls.hierarchy.elim legacyBase (·.bestBase)
      let tail := (Core.Closure.Class.vectorBase heap (.linkedClass cls)).toOption.map (·.mro.tail)
      let tail := cls.hierarchy.elim (tail.getD []) (·.mro)
      Json.mkObj [("id", toJson cls.identity.address), ("name", toJson cls.name),
        ("module", toJson (text cls.moduleName)), ("bases", toJson (bases.map identity)),
        ("best", identity best), ("tail", toJson (tail.map identity))]
    | _ => Json.null
  Json.mkObj [("bindings", Json.mkObj (names.map fun name => (name, binding (lookup name)))),
    ("cells", toJson heap.next), ("error", error)]

private def compareType (label : String) (source : Source.Module) (names : List String) : IO Unit := do
  let result ← match compile source with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let base : Namespace := ⟨[], [("object", .stockObjectClass), ("type", .stockTypeClass),
        ("int", .builtin .int), ("list", .builtin .list), ("TypeError", .exceptionClass .typeError),
        ("ValueError", .exceptionClass .valueError), ("___assertRaises", .helper (.assertRaises .empty))]⟩
      let space := Seeded.linkedClassSeed base (Core.Text.ofString "__main__")
      let initial := Seeded.callbackSession space .empty
      let (_, state) := Run.runPrefix compiled.table 4096 (.ready initial compiled.instructions)
      let ordinary ← match state with
        | .finished reached completion =>
          let error := match completion with
            | .normal => Json.null
            | .raised value => runtimeView value
            | .assertionError => errorView (.empty .assertionError)
            | other => toJson (reprStr other)
          pure (snapshot reached.heap reached.globals names error)
        | _ => throw (IO.userError "ordinary step budget")
      let reached := Seeded.run space compiled
      let error := match reached.completion with
        | .ok () => Json.null
        | .error (.raised (.runtime value)) => runtimeView value
        | .error (.raised value) => value.handlerInstance?.elim (toJson (reprStr value)) errorView
        | .error other => toJson (reprStr other)
      let seeded := snapshot reached.heap (fun n => (reached.residual.lookupGlobal n).bind Seeded.ordinaryValue?) names error
      pure (Json.mkObj [("ordinary", ordinary), ("seeded", seeded)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", result)]).compress)
'''


def oracle(code):
    caught = []

    def expect(error, callee, *args):
        try:
            callee(*args)
        except error as exc:
            caught.append([type(exc).__name__, str(exc)])
        else:
            raise AssertionError()

    space = {'__name__': '__main__', '___assertRaises': expect}
    error = None
    try:
        exec(compile(code, '<fixture>', 'exec'), space)
    except Exception as exc:
        error = [type(exc).__name__, str(exc)]
    roots = {object: 'object', int: 'int', list: 'list'}
    identities = {}

    def identity(value):
        return roots[value] if value in roots else identities.setdefault(value, len(identities))

    def view(value):
        if value is object:
            return 'exact object class'
        if not isinstance(value, type):
            return value if type(value) is int else None
        return dict(id=identity(value), name=value.__name__, module=value.__module__,
                    bases=list(map(identity, value.__bases__)), best=identity(value.__base__),
                    tail=list(map(identity, value.__mro__[1:])))

    return dict(error=error, bindings={name: view(space.get(name)) for name in NAMES}), caught


def normalize(observed):
    ids = {}

    def identity(value):
        return value if isinstance(value, str) else ids.setdefault(value, len(ids))

    bindings = {}
    for name in NAMES:
        value = observed['bindings'][name]
        bindings[name] = (dict(value, id=identity(value['id']), bases=list(map(identity, value['bases'])),
                               best=identity(value['best']), tail=list(map(identity, value['tail'])))
                          if isinstance(value, dict) else value)
    return dict(bindings=bindings, error=observed['error'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rigorous', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parent.parent
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    quote = emitter['quote']
    pin = (args.rigorous / 'tests/python/programs' / PIN).read_bytes()
    assert hashlib.sha256(pin).hexdigest() == DIGEST
    fixture = pin.decode('ascii')
    # Each bare call exposes the exact error delivered before the helper matches it.
    cases = {'fixture': fixture}
    prefix = ''
    for line in fixture.splitlines(keepends=True):
        if line.startswith('___assertRaises(TypeError, type, '):
            params = line.removeprefix('___assertRaises(TypeError, type, ')
            cases[f'uncaught_{len(cases)}'] = prefix + 'type(' + params
        prefix += line
    old = 'C = 13\n'
    cases.update({
        'live_alias': 'class A: pass\nalias = A\n' + old + 'C = type("D", (A, alias), {})\n',
        'live_parents': 'class A: pass\nclass B: pass\nalias = A\n' +
            'A = type("Λ", (alias, B), {"__module__": "explicit"})\n' +
            'assert A.__mro__ == (A, alias, B, object)\nassert A.__module__ == "explicit"\n',
        'empty_bases_namespace_alias': 'roots = ()\nspace = {"__module__": "explicit"}\n' +
            'C = type("D", roots, space)\nassert C.__bases__ == (object,)\nafter = 7\n',
        'separate_unary_query': 'x = object()\nC = type(x)\n',
        'bad_name_before_bad_bases': old + 'C = type(7, 8, {})\nafter = 7\n',
        'bad_bases_before_bad_dict': old + 'C = type("D", 8, 9)\n',
        'bad_dict_before_metaclass': old + 'C = type("D", (int, 7), 9)\n',
        'scalar_metaclass': old + 'C = type("D", (7,), {})\n',
        'layout_before_null': old + 'C = type("D\\0", (int, list), {})\n',
        'null_before_duplicate': 'class A: pass\n' + old + 'C = type("D\\0", (A, A), {})\n',
        'later_operand_before_bad_name': old + 'C = type(7, (missing,), {})\n',
        'later_operand_before_shadow_error': old + 'type = 7\nC = type("D", (), late_missing)\n',
        'shadowed_type': old + 'type = 7\nC = type("D", (), {})\n',
        'shadowed_helper': '___assertRaises = 7\n___assertRaises(TypeError, type, "D", (), {})\n',
        'wrong_exception': '___assertRaises(ValueError, type, "D", (int, list), {})\n',
        'unexpected_return': '___assertRaises(TypeError, type, "D", (), {"__module__": "explicit"})\n',
        'unsupported_implicit_module': old + 'C = type("D", (), {})\n',
        'unsupported_namespace': old + 'C = type("D", (), {"__slots__": "x"})\n',
    })
    snippets, expected, caught = [], {}, {}
    for i, (label, code) in enumerate(cases.items()):
        expected[label], caught[label] = oracle(code)
        tree = ast.parse(code, feature_version=(3, 7))
        _, marker, tail = emitter['emit'](tree, code).partition('public def pythonSource')
        assert marker
        names = emitter['lean_list'](map(quote, NAMES))
        snippets.append(f'section\nopen Source\nprivate def program_{i}' + tail.replace(' : Module ', ' : Source.Module ', 1)
                        + f'#eval compareType {quote(label)} program_{i} {names}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + LEAN, snippets)
    args.output.write_text(json.dumps(dict(cpython=expected, caught=caught, lean=rows, pin={PIN: DIGEST}),
                                      indent=2, sort_keys=True) + '\n')
    assert rows.keys() == cases.keys()
    assert caught['fixture'] == [expected[f'uncaught_{i}']['error'] for i in range(1, 5)]
    assert all(error[0] == 'TypeError' for error in caught['fixture'])
    for label, row in rows.items():
        assert row['ordinary'] == row['seeded'] or label.startswith('unsupported_'), (label, row)
        for observed in row.values():
            if label.startswith('unsupported_'):
                assert expected[label]['error'] is None
                assert observed['bindings']['C'] == 13 and observed['cells'] == 1, (label, observed)
                assert isinstance(observed['error'], str) and 'unsupported' in observed['error'], (label, observed)
            else:
                assert normalize(observed) == expected[label], (label, observed, expected[label])
    print(f'passed: {2 * (len(cases) - 2)} Ordinary/Seeded comparisons and four unsupported observations')


if __name__ == '__main__':
    main()
