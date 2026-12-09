#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Differential for the checked cold-package profile using stock CPython 3.13.5."""
import argparse
import ast
import json
from pathlib import Path
import runpy
import sys
import tempfile


LEAN = r'''
open Core.Closure
open Core.Closure.Executor (loadedLocalModule? readLocalModuleMember)

private def errorView (value : ExceptionInstance) : Json :=
  let kind := match value.classify with
    | .importError => "ImportError"
    | .assertionError => "AssertionError"
    | kind => reprStr kind
  let message := value.stockStr?.map fun text => String.ofList (text.points.map fun p => Char.ofNat p.toNat)
  toJson (kind, message.getD "<unrepresented>")

private def exports (entry : Option LocalModule) : Json :=
  match entry with
  | none => Json.null
  | some entry => Json.mkObj (entry.exports.map fun (name, value) =>
      (name, match value with | .int n => toJson n | _ => toJson (reprStr value)))

private def view (heap : Heap) (binding : Option Value) (error : Json) : Json :=
  let parent := loadedLocalModule? heap "package1"
  let child := loadedLocalModule? heap "package1.module3"
  let published := match parent, child with
    | some parent, some child =>
      match readLocalModuleMember heap (.localModule parent) "module3" false with
      | .ok (.localModule published) => published == child
      | _ => false
    | _, _ => false
  Json.mkObj [("parent", exports parent), ("child", exports child), ("published", toJson published),
    ("binding", match binding with
      | some (.int n) => toJson n
      | some (.localModule value) => toJson value.name
      | _ => Json.null), ("error", error)]

private def ordinary {source : Source.Module} (compiled : Compiled source) (heap : Heap) : Heap × Json :=
  let (_, state) := Run.runPrefix compiled.table 4096
    (.ready { (Run.seed .empty) with heap := heap } compiled.instructions)
  match state with
  | .finished reached completion =>
    let error := match completion with
      | .normal => Json.null
      | .raised value => value.handlerInstance?.elim (toJson (reprStr value)) errorView
      | .assertionError => errorView (.empty .assertionError)
      | other => toJson (reprStr other)
    (reached.heap, view reached.heap (reached.globals "package1") error)
  | _ => (heap, toJson ("step budget" : String))

private def seeded {source : Source.Module} (compiled : Compiled source) (heap : Heap) : Heap × Json :=
  let reached := Seeded.run .empty compiled heap
  let error := match reached.completion with
    | .ok () => Json.null
    | .error (.raised value) => value.handlerInstance?.elim (toJson (reprStr value)) errorView
    | .error other => toJson (reprStr other)
  (reached.heap, view reached.heap ((reached.residual.lookupGlobal "package1").bind Seeded.ordinaryValue?) error)

private def twice (execute : Heap → Heap × Json) : Json :=
  let (first, v1) := execute .empty
  let (second, v2) := execute first
  Json.mkObj [("attempts", toJson [v1, v2]), ("heap_sizes", toJson [first.next, second.next])]

private def diff (path : String) (source : Source.Module) (parent child : LocalModules.Input) : IO Unit := do
  let data ← match LocalModules.Manifest.checkCold parent child with
    | none => pure (Json.mkObj [("admitted", toJson false)])
    | some manifest => do
      let .ok compiled := compileWithLocalModules source (some manifest)
        | throw (IO.userError s!"consumer rejected: {path}")
      let some plan := manifest.cold | throw (IO.userError "not a cold manifest")
      let trace := match plan.initialize with
        | .ok () reached | .error _ reached => reached.trace.reverse.map reprStr
      pure (Json.mkObj [("admitted", toJson true), ("ordinary", twice (ordinary compiled)),
        ("seeded", twice (seeded compiled)), ("trace", toJson trace)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson path), ("data", data)]).compress)
'''


def oracle(directory, source):
    timeline = []
    def registry():
        parent, child = (sys.modules.get(n) for n in ('package1', 'package1.module3'))
        def exports(module):
            return None if module is None else {k: v for k, v in vars(module).items() if type(v) is int}
        return dict(parent=exports(parent), child=exports(child),
                    published=parent is not None and child is not None and getattr(parent, 'module3', None) is child)

    def trace(frame, event, _):
        path = Path(frame.f_code.co_filename)
        if path.parent == directory / 'package1' and event in ('call', 'line', 'return', 'exception'):
            timeline.append(dict(file=path.name, event=event, line=frame.f_lineno, **registry()))
            return trace
        return None

    sys.path.insert(0, str(directory))
    attempts, bindings = [], []
    try:
        sys.settrace(trace)
        for _ in range(2):
            env = {'__name__': '__main__'}
            error = None
            try:
                exec(compile(source, '<consumer>', 'exec'), env)
            except Exception as exc:
                error = [type(exc).__name__, str(exc)]
            bound = env.get('package1')
            bindings.append(bound)
            attempts.append(dict(error=error, binding=getattr(bound, '__name__', bound), **registry()))
            if hasattr(bound, '__name__'):
                assert bound is sys.modules['package1']
    finally:
        sys.settrace(None)
        sys.path.remove(str(directory))
        for name in ('package1', 'package1.module3'):
            sys.modules.pop(name, None)
    return dict(attempts=attempts, reused_parent=bindings[0] is not None and bindings[0] is bindings[1], timeline=timeline)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rigorous', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parent.parent
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    corpus = args.rigorous / 'tests/python'
    replay['verify_sources'](corpus, replay['COLD_IMPORT_HASHES'])
    original, parent, child = ((corpus / 'programs' / replay[key]).read_bytes().decode('ascii') for key in
                               ('COLD_IMPORT_PROGRAM', 'PACKAGE_IMPORT_PARENT', 'COLD_IMPORT_CHILD'))
    sentinel = 'package1 = 17\n' + original
    cases = {
        'unchanged': (original, parent, child),
        'latest_and_alias': (original + 'import package1 as again\nassert package1 is again\n'
                             'assert again.module3.y == 5\n', 'x = 1\n' + parent,
                             child.replace('import x\nassert x', 'import x as seen\nassert seen')),
        'early_read': (sentinel, parent.replace('x = 5\n', ''), 'before = 9\n' + child),
        'child_assert': (sentinel, parent, child.replace('assert x == 5', 'assert x == 6')),
        'late_parent_assert': (sentinel, parent.replace('assert y == 5', 'assert y == 6'), child),
    }
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    quote = emitter['quote']
    def emit(source, name):
        _, marker, tail = emitter['emit'](ast.parse(source, feature_version=(3, 7)), source).partition('public def pythonSource')
        assert marker
        return 'private def ' + name + tail.replace(' : Module ', ' : Source.Module ', 1)

    with tempfile.TemporaryDirectory(prefix='cold-python-') as tmp:
        observed, snippets = {}, []
        for i, (label, (source, parent, child)) in enumerate(cases.items()):
            directory = Path(tmp) / label
            package = directory / 'package1'
            package.mkdir(parents=True)
            p, c = package / '__init__.py', package / 'module3.py'
            p.write_bytes(parent.encode('ascii'))
            c.write_bytes(child.encode('ascii'))
            observed[label] = oracle(directory, source)
            snippets.append(f'section\nopen Source\n{emit(source, f"program_{i}")}'
                            f'{emit(parent, f"parent_{i}")}{emit(child, f"child_{i}")}'
                            f'#eval diff {quote(label)} program_{i} '
                            f'⟨"package1", {quote(str(p))}, parent_{i}⟩ '
                            f'⟨"package1.module3", {quote(str(c))}, child_{i}⟩\nend\n')
        lean = replay['run_batch'](repo, replay['PREAMBLE'] + LEAN, snippets)
        args.output.write_text(json.dumps(dict(cpython=observed, lean=lean), indent=2).replace(tmp, '<fixtures>') + '\n')
        for label, row in lean.items():
            attempts = observed[label]['attempts']
            if label == 'late_parent_assert':
                assert row == {'admitted': False}
                assert all(a['parent'] is None and a['child'] == {'x': 5, 'y': 5} and not a['published'] for a in attempts)
                continue
            for runner in ('ordinary', 'seeded'):
                sizes = [2, 2] if attempts[0]['error'] is None else [0, 0]
                assert row[runner] == dict(attempts=attempts, heap_sizes=sizes), (label, runner, row[runner], attempts)
            timeline = observed[label]['timeline']
            calls = {file: [t for t in timeline if t['file'] == file and t['event'] == 'call']
                     for file in ('__init__.py', 'module3.py')}
            assert all(len(events) == (1 if attempts[0]['error'] is None else 2) for events in calls.values())
            assert all(t['parent'] == {} and t['child'] is None for t in calls['__init__.py'])
            expected_x = None if label == 'early_read' else 5
            assert all(t['child'] == {} and not t['published'] and t['parent'].get('x') == expected_x
                       for t in calls['module3.py'])
            events = [e.rsplit('Event.', 1)[-1] for e in row['trace']]
            expected = 'none' if expected_x is None else '(some 5)'
            assert f'readParent "x" {expected}' in events, events
            if attempts[0]['error'] is None:
                assert observed[label]['reused_parent']
                child_return = next(t for t in timeline if t['file'] == 'module3.py' and t['event'] == 'return')
                parent_return = next(t for t in timeline if t['file'] == '__init__.py' and t['event'] == 'return')
                assert child_return['child']['y'] == 5 and 'y' not in child_return['parent'] and not child_return['published']
                assert parent_return['published'] and parent_return['parent']['y'] == 5
                assert events.index('publishChild') < events.index('readChild "y" 5')
            else:
                assert 'publishChild' not in events
                assert '.child' in events[-2] and events[-2].startswith('remove')
                assert '.parent' in events[-1] and events[-1].startswith('remove')
    print('passed: 16 Ordinary/Seeded cold-or-repeated observations and one rejected late-failure boundary')


if __name__ == '__main__':
    main()
