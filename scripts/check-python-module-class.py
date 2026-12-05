#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the bounded module-class slice against stock CPython 3.13.5."""
import argparse
import ast
import builtins
import hashlib
import json
from pathlib import Path
import runpy
import sys

PINS = {
    'testclasses1': '2410db160e7debcec41a81c9e42918174033ca919598ca87bc40e09108236bf9',
    'testclasses2': 'f930551f38ee59233246077d541eac27e35a51912ea34ebb098d5541799ba5fa',
    'testclasses3': 'ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b',
    'testclasses4': '61259bbf2649882d1df8756d3afad65cdab02b9b458c585c448bedebf41d80eb',
    'testclasses7': '16bf1beb504c8c12b4883a9f3441b6684ad4ea69ac8501396aa1471f7893c4a2',
    'testclasses8': '0f0bfe5db21c9e8a12f48797a627d86ecfa959794469c1ea1612c531d82eb39b',
    'testclasses9': '7492f493143c479e04adb23eb6405b4d1be6af8d23f8ab519e3b14e497a98abb',
    'testbools8': '7c7c858aff9404e9d49fbb471abcec1c5f13956a59f0efe41050f3c4e473e758',
}
NAMES = ['saved', 'A', 'alias', 'B', 'C', 'D', 'before', 'after', 'x', 'y']

LEAN = r'''
open Core.Closure (ClassIdentity ClassPair Heap RuntimeError ExceptionInstance Value)
open Core.Module.SeededCall (Namespace)

private def text (value : Core.Text) : String :=
  String.ofList (value.points.map fun p => Char.ofNat p.toNat)

private def errorView (value : ExceptionInstance) : Json :=
  let kind := match value.classify with
    | .attributeError => "AttributeError"
    | .assertionError => "AssertionError"
    | .nameError => "NameError"
    | .typeError => "TypeError"
    | kind => reprStr kind
  toJson (kind, (value.stockStr?.map text).getD "<unrepresented>")

private def runtimeView (value : RuntimeError) : Json :=
  match value with
  | .missingBuildClass => toJson ("NameError", "__build_class__ not found")
  | _ => value.handlerInstance?.elim (toJson (reprStr value)) errorView

private def identity : ClassIdentity → Json
  | .object => toJson "object"
  | .int => toJson "int"
  | .list => toJson "list"
  | .linked id => toJson id.address

private def pairView (pair : ClassPair) : Json :=
  Json.mkObj [("bases", toJson [identity pair.left, identity pair.right]),
    ("best", identity pair.bestBase), ("tail", toJson (pair.mro.map identity))]

private def snapshot (heap : Heap) (lookup : String → Option Value) (names : List String) (error : Json) : Json :=
  let binding : Option Value → Json
    | some (.int n) => toJson n
    | some (.linkedClass cls) => Json.mkObj [("id", toJson cls.identity.address), ("name", toJson cls.name),
        ("module", toJson (text cls.moduleName)), ("base", toJson (cls.base.map fun c => c.address)),
        ("pair", cls.pair.elim Json.null pairView),
        ("fields", Json.mkObj (cls.attributes.map fun (key, field) =>
          (key, match field with | .int n => toJson n | _ => toJson (reprStr field))))]
    | _ => Json.null
  Json.mkObj [("bindings", Json.mkObj (names.map fun name => (name, binding (lookup name)))),
    ("cells", toJson heap.next), ("error", error)]

private def compareClass (label mode : String) (source : Source.Module) (names : List String) : IO Unit := do
  let result ← match compile source with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let base : Namespace := ⟨[], [("object", .stockObjectClass), ("exec", .builtin .exec),
        ("int", .builtin .int), ("list", .builtin .list)]⟩
      let stock := Seeded.linkedClassSeed base (Core.Text.ofString "__main__")
      let space := if mode == "no_builder" then
          { stock with builtins := base.builtins }
        else if mode == "no_name" then { stock with moduleGlobals := [] }
        else stock
      if mode == "exec" then
        let key name : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)
        let dict := Core.Closure.namespaceDictionaryData [(key "__name__", .atom (.text (Core.Text.ofString "builtins"))),
          (key "__build_class__", .buildClass)]
        let (identity, heap) := Heap.empty.allocate dict
        let reached := Seeded.runWithFrameBuiltins stock compiled heap ⟨identity.address⟩
        pure (Json.mkObj [("exec_normal", toJson reached.completion.isOk)])
      else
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


def oracle(source, mode):
    namespace = dict(vars(builtins))
    env = {'__builtins__': namespace, '__name__': '__main__'}
    if mode == 'no_builder':
        del namespace['__build_class__']
    if mode == 'no_name':
        del namespace['__name__'], env['__name__']
    error = None
    try:
        exec(compile(source, '<fixture>', 'exec'), env)
    except Exception as exc:
        error = [type(exc).__name__, str(exc)]
    if mode == 'exec':
        return {'exec_normal': error is None}
    ids = {}
    roots = {object: 'object', int: 'int', list: 'list'}

    def identity(value):
        return roots[value] if value in roots else ids.setdefault(value, len(ids))

    def view(value):
        if not isinstance(value, type):
            return value if type(value) is int else None
        address = identity(value)
        pair = len(value.__bases__) == 2
        return {'id': address, 'name': value.__name__, 'module': value.__module__,
                'base': None if pair or value.__base__ is object else identity(value.__base__),
                'pair': {'bases': [identity(b) for b in value.__bases__], 'best': identity(value.__base__),
                         'tail': [identity(b) for b in value.__mro__[1:]]} if pair else None,
                'fields': {k: v for k, v in vars(value).items() if not k.startswith('__')}}
    bindings = {name: view(env.get(name)) for name in NAMES}
    return dict(bindings=bindings, cells=len(ids), error=error)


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
    corpus = args.rigorous / 'tests/python/programs/original/k-python/programs'
    pins = {}
    for name, digest in PINS.items():
        source = (corpus / (name + '.py')).read_bytes()
        assert hashlib.sha256(source).hexdigest() == digest
        pins[name] = source.decode('ascii')
    cases = {
        'testbools8': ('stock', pins['testbools8']),
        'testclasses4': ('exec', pins['testclasses4']),
        'testclasses1_A_prefix': ('stock', pins['testclasses1'].split('class B(', 1)[0]),
        'testclasses1_B_prefix': ('stock', pins['testclasses1'].split('class C(', 1)[0]),
        'testclasses1_full': ('reject:C', pins['testclasses1']),
        **{f'testclasses{i}': (f'reject:{name}', pins[f'testclasses{i}'])
           for i, name in [(2, 'A'), (3, 'M2'), (7, 'A'), (8, 'A'), (9, 'A')]},
        'live_namespace_and_identity': ('stock', '''before = 3
__build_class__ = 16
class A:
  x = before
  y = x
  x = 5
saved = A
class A(saved):
  z = 8
alias = A
assert alias is A
assert A.__bases__ == (saved,)
assert A.__mro__ == (A, saved, object)
assert saved.y == 3
assert A.y == 3
assert A.x == 5
'''),
        'builder_before_base': ('no_builder', 'A = 13\nclass A(missing):\n  x = missing_body\nafter = 7\n'),
        'base_before_name': ('no_name', 'A = 13\nclass A(missing):\n  x = missing_body\nafter = 7\n'),
        'name_before_body': ('no_name', 'A = 13\nclass A:\n  x = missing_body\nafter = 7\n'),
        'body_before_invalid_base_call': ('stock', 'A = 13\nclass A(1):\n  x = missing_body\nafter = 7\n'),
        'invalid_base_after_body': ('stock', 'A = 13\nclass A(1):\n  x = 5\nafter = 7\n'),
        'missing_class_field': ('stock', 'class A: pass\nassert A.absent == 5\nafter = 7\n'),
        'missing_lineage_operand': ('stock', 'class A: pass\nassert A.__mro__ == (A, missing)\nafter = 7\n'),
        'pair_diamond': ('stock', '''class A:
  x = 3
class B(A): pass
class C(A):
  x = 8
before = 7
class D(B, C):
  y = before
assert D.__mro__ == (D, B, C, A, object)
assert D.__bases__ == (B, C)
assert D.x == 8
assert D.y == 7
'''),
        'pair_layout_right_wins': ('stock', '''class A: pass
class B(A, int):
  x = 8
assert B.__mro__ == (B, A, int, object)
assert B.x == 8
'''),
        'pair_list_layout': ('stock', '''class A: pass
class B(list, A): pass
assert B.__mro__ == (B, list, A, object)
'''),
        'pair_base_order': ('stock', 'D = 13\nclass D(first_missing, second_missing): pass\nafter = 7\n'),
        'pair_second_before_body': ('stock', 'D = 13\nclass D(int, missing):\n  x = body_missing\nafter = 7\n'),
        'pair_builder_before_operands': ('no_builder', 'D = 13\nclass D(first_missing, second_missing): pass\n'),
        'pair_layout_conflict': ('stock', 'D = 13\nclass D(int, list): pass\nafter = 7\n'),
        'pair_body_before_layout': ('stock', 'D = 13\nclass D(int, list):\n  x = body_missing\nafter = 7\n'),
        'pair_mro_conflict': ('stock', 'class A: pass\nclass B(A): pass\nD = 13\nclass D(A, B): pass\nafter = 7\n'),
        'pair_body_before_mro': ('stock', 'class A: pass\nclass B(A): pass\nD = 13\nclass D(A, B):\n  x = body_missing\nafter = 7\n'),
        'pair_duplicate_alias': ('stock', 'class A: pass\nalias = A\nD = 13\nclass D(A, alias): pass\nafter = 7\n'),
    }
    snippets, expected = [], {}
    for i, (label, (mode, source)) in enumerate(cases.items()):
        if not mode.startswith('reject:'):
            expected[label] = oracle(source, mode)
        else:
            # The full pins succeed in stock CPython; the class support here is deliberately narrower.
            env = {'__name__': '__main__'}
            exec(compile(source, label, 'exec'), env)
            expected[label] = {'normal': True}
        _, marker, tail = emitter['emit'](ast.parse(source, feature_version=(3, 7)), source).partition('public def pythonSource')
        assert marker
        names = emitter['lean_list'](map(quote, NAMES))
        snippets.append(f'section\nopen Source\nprivate def program_{i}' + tail.replace(' : Module ', ' : Source.Module ', 1)
                        + f'#eval compareClass {quote(label)} {quote(mode)} program_{i} {names}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + LEAN, snippets)
    args.output.write_text(json.dumps(dict(cpython=expected, lean=rows, pins=PINS), indent=2, sort_keys=True) + '\n')
    assert rows.keys() == cases.keys()
    for label, observed in rows.items():
        if cases[label][0].startswith('reject:'):
            name = cases[label][0].split(':')[1]
            assert f'.moduleClassProfile "{name}"' in observed.get('rejected', ''), (label, observed)
        elif cases[label][0] == 'exec':
            assert observed == expected[label] == {'exec_normal': True}, observed
        else:
            assert observed == {runner: expected[label] for runner in ('ordinary', 'seeded')}, (label, observed, expected[label])
    count = sum(mode not in ('exec',) and not mode.startswith('reject:') for mode, _ in cases.values())
    print(f'passed: {2 * count} Ordinary/Seeded observations, unchanged bounded exec, and six rejection cutoffs')


if __name__ == '__main__':
    main()
