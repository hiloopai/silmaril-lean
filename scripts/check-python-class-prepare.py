#!/usr/bin/env python3
"""Differential for the reached header and live ordinary prepare phase."""
import argparse
import ast
import builtins
import hashlib
import inspect
import json
from pathlib import Path
import runpy
import sys

LEAN = r'''
open Core.Closure.Executor.ClassPrepare (Outcome)

private def comparePreparePhase (label : String) (retained : Source.Module) (source : PreparedClass.LocatedBody)
    (profile : String) : IO Unit := do
  let header := PreparedClass.checkHeader? source
  let emit (value : Json) := IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", value)]).compress)
  if profile == "reject" then
    emit (toJson header.isNone)
    return
  let some header := header | throw (IO.userError "header check")
  let .ok compiled := compile retained | throw (IO.userError s!"retained compile: {label}")
  let seed := Seeded.linkedClassSeed ⟨[], [("type", .stockTypeClass)]⟩ (Core.Text.ofString "fixture")
  let (_, state) := Run.runPrefix compiled.table 4096 (.ready (Seeded.callbackSession seed .empty) compiled.instructions)
  let .finished reached .normal := state | throw (IO.userError "retained class run")
  let some (.linkedClass selected) := reached.globals "M2" | throw (IO.userError "metaclass")
  let (space, heap) := reached.heap.materializeDictionary [(Core.Closure.Class.Prepared.key "a", .int 1)]
  let globals : GlobalLookup := fun key => match key with
    | "Alias" => some (.linkedClass selected)
    | "object" => some .stockObjectClass
    | "space" => some (.dictionary space)
    | "C" => some (.int 13)
    | _ => reached.globals key
  let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  let builder := if profile == "missing_builder" then Core.Closure.Class.Builder.missing else .stock
  let run := Core.Closure.Executor.ClassPrepare.run compiled.table globals builder frame header 4096
  let recView := fun (heap : Heap) =>
    match heap.lookupGlobal globals "marker" with
    | some (.int marker) => toJson marker
    | _ => Json.null
  let destination := fun (heap : Heap) => match heap.lookupGlobal globals "C" with
    | some (.int 13) => true
    | _ => false
  let (events, outcome) := run heap
  match outcome with
  | .failed after failure => do
    unless destination after do throw (IO.userError "failed prepare published destination")
    if profile == "allocation_before_failure" || profile == "refuse_value" then
      unless after.next == heap.next + 1 do throw (IO.userError "operand allocation lost or replayed")
    if profile == "missing_builder" || profile == "duplicate" then
      unless after.next == heap.next && events.isEmpty do throw (IO.userError "unexpected early allocation or invocation")
    let error := match failure with | .defined error => runtimeView error | _ => toJson "profile refusal"
    emit (Json.mkObj [("error", error), ("marker", recView after)])
  | .pending _ => throw (IO.userError "unexpected pending fixture/control")
  | .reached after invocation object => do
    unless destination after && invocation.binding.selected = selected do
      throw (IO.userError "prepare published or used wrong metaclass")
    let .enter (.function entered) :: _ := events | throw (IO.userError "no normal function call")
    unless entered.code == invocation.binding.hook.function.code do throw (IO.userError "wrong live code row")
    let (arity, collector) ← match invocation.arguments with
      | [.text className, .tuple []] => pure (text className, none)
      | [.text className, .tuple [], .dictionary arg] => pure (text className, some arg)
      | _ => throw (IO.userError "unexpected implicit or extra positional value")
    let received := invocation.binding.forwarded.map fun (key, value) => (key, Core.Module.Dictionary.NamespaceValue.atom value)
    let kwargs ← match collector with
      | none => pure Json.null
      | some id => orderedView <$> liveEntries after id
    let entries ← liveEntries after object
    let shape := if object == space then "input" else if collector == some object then "kwargs" else "fresh"
    let repeated := if profile == "repeat" then
      match (run after).2 with
      | .reached later _ second => second != object && later.namespaceDictionaryEntries? object == some entries
      | _ => false
      else true
    unless repeated do throw (IO.userError "fresh kwargs not independent")
    emit (Json.mkObj [("error", Json.null), ("marker", recView after), ("name", toJson arity),
      ("forwarded", orderedView received), ("kwargs", kwargs), ("namespace", orderedView entries), ("alias", toJson shape)])
'''


class ObservedPrepare(Exception):
    pass


def oracle(retained, source, profile):
    env = {'__name__': 'fixture', '__builtins__': dict(vars(builtins)), 'space': {'a': 1}, 'C': 13}
    exec(compile(retained, '<retained>', 'exec'), env)
    cls = env['M2']
    assert inspect.isfunction(cls.__prepare__) and cls.__prepare__ is vars(cls)['__prepare__']
    env['Alias'] = cls
    if profile == 'missing_builder':
        del env['__builtins__']['__build_class__']
    results = []
    prepared_objects = []
    collector_objects = []
    forwarded = []

    def trace(frame, event, arg):
        active_cls = env['M2']
        if frame.f_code is not active_cls.__prepare__.__code__:
            return trace
        assert inspect.isfunction(active_cls.__prepare__) and active_cls.__prepare__ is vars(active_cls)['__prepare__']
        if event == 'call':
            args = frame.f_locals
            assert args['name'] == 'C' and args['bases'] == ()
            forwarded[:] = args.get('kw', args.get('kwargs', {})).items()
        if event == 'return' and type(arg) is dict:
            kwargs = frame.f_locals.get('kw', frame.f_locals.get('kwargs'))
            prepared_objects.append(arg)
            collector_objects.append(kwargs)
            alias = 'input' if arg is env['space'] else 'kwargs' if arg is kwargs else 'fresh'
            results.append(dict(error=None, marker=env.get('marker'), name=frame.f_locals['name'],
                                forwarded=forwarded.copy(), kwargs=None if kwargs is None else list(kwargs.items()),
                                namespace=list(arg.items()), alias=alias))
            raise ObservedPrepare
        return trace

    for _ in range(2 if profile == 'repeat' else 1):
        sys.settrace(trace)
        try:
            exec(compile(source, '<header>', 'exec'), env)
        except ObservedPrepare:
            assert env['C'] == 13
        except Exception as exc:
            assert env['C'] == 13
            if profile in ('refuse_meta', 'refuse_value', 'refuse_single'):
                return {'error': 'profile refusal', 'marker': None}
            return {'error': [type(exc).__name__, str(exc)], 'marker': env.get('marker')}
        else:
            if profile in ('refuse_value', 'refuse_single'):
                return {'error': 'profile refusal', 'marker': None}
            raise AssertionError('expected phase observation')
        finally:
            sys.settrace(None)
    if profile == 'repeat':
        assert prepared_objects[0] is not prepared_objects[1] and collector_objects[0] is not collector_objects[1]
        assert collector_objects[0] is prepared_objects[0] and list(prepared_objects[0].items()) == results[0]['namespace']
        assert results[0] == results[1]
    if profile in ('refuse_value', 'refuse_single'):
        return {'error': 'profile refusal', 'marker': None}
    return results[0]


def hook(body, formals='name, bases, **kw', single=False):
    return ('class M2(type):\n' + f' def __prepare__({formals}):\n' +
            ''.join('  ' + line + '\n' for line in body.splitlines()) +
            ('' if single else ' def __init__(self, name, bases, space, **kw): pass\n'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    previous = runpy.run_path(str(repo / 'scripts/check-python-prepared-class.py'))['LEAN']
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    quote = emitter['quote']
    pin = (args.corpus / 'tests/python/programs/original/k-python/programs/testclasses3.py').read_bytes()
    assert hashlib.sha256(pin).hexdigest() == 'ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b'
    retained, exact = (b''.join(pin.splitlines(keepends=True)[:n]) for n in (24, 26))
    assert hashlib.sha256(retained).hexdigest() == '0affa341dfdff17bb67a2da3e57a20014b7fbb44f37cf58e0c30f010659b3f8f'
    assert hashlib.sha256(exact).hexdigest() == 'bb50a5887e12a1828be6c49e00471096b7151e74898979fb56bb665b2623eef9'
    plain = hook('return kw')
    cases = {
        'exact_line26': (retained.decode('ascii'), exact.decode('ascii'), 'exact'),
        'alias_keyword_order_and_fresh_collectors': (hook('kw["x"] = 7\nreturn kw'), 'class C(x=5, metaclass=Alias, y=9): pass', 'repeat'),
        'returned_input_alias': (hook('global marker\nmarker = 8\nreturn space'), 'class C(metaclass=M2, x=5): pass', 'normal'),
        'empty_collector': (plain, 'class C(metaclass=M2): pass', 'normal'),
        'fixed_without_collector': (hook('return {}', 'name, bases'), 'class C(metaclass=M2): pass', 'normal'),
        'positional_only_keyword_passthrough': (hook('return kw', 'name, bases, /, **kw'), 'class C(name=4,metaclass=M2): pass', 'normal'),
        'reached_hook_assertion': (hook('global marker\nmarker = 8\nassert False'), 'class C(metaclass=M2, x=5): pass', 'normal'),
        'defined_nonmapping': (hook('global marker\nmarker = 8\nreturn 7'), 'class C(metaclass=M2): pass', 'normal'),
        'multiple_values_before_hook': (plain, 'class C(metaclass=M2, name=4): pass', 'duplicate'),
        'earlier_keyword_before_meta': (plain, 'class C(x=first_missing, metaclass=also_missing): pass', 'normal'),
        'first_metadata_failure': (plain, 'class C(metaclass=also_missing, x=first_missing): pass', 'normal'),
        'later_operand_before_invalid_meta': (plain, 'class C(metaclass=7, x=object(), y=missing): pass', 'allocation_before_failure'),
        'later_operand_before_duplicate_binder': (plain, 'class C(metaclass=M2, name=4, x=missing): pass', 'normal'),
        'missing_builder_before_nullary_operand': (plain, 'class C(x=object(), metaclass=M2): pass', 'missing_builder'),
        'nonclass_metaclass_refusal': (plain, 'class C(metaclass=7, x=5): pass', 'refuse_meta'),
        'non_scalar_keyword_refusal': (plain, 'class C(metaclass=M2, x=object()): pass', 'refuse_value'),
        'legacy_single_hook_refusal': (hook('return kw', single=True), 'class C(metaclass=M2, x=5): pass', 'refuse_single'),
        'reject_expanded_keywords': (plain, 'class C(metaclass=M2, **kw): pass', 'reject'),
        'reject_positional_base': (plain, 'class C(object, metaclass=M2): pass', 'reject'),
        'reject_unprofiled_operand': (plain, 'class C(metaclass=M2, x=f(1)): pass', 'reject'),
    }
    expected, snippets = {}, []
    for i, (label, (body, source, profile)) in enumerate(cases.items()):
        expected[label] = True if profile == 'reject' else oracle(body, source, profile)
        _, marker, tail = emitter['emit'](ast.parse(body), body).partition('public def pythonSource')
        assert marker
        located = emitter['located_class_body'](ast.parse(source), 'C')
        snippets.append(f'section\nopen Source\nprivate def retained_{i}' + tail.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval comparePreparePhase {quote(label)} retained_{i} {located} {quote(profile)}\nend\n')
    mod = 'Silmaril.Languages.Python.Compile.ModuleEntry.Functions.PreparedClass.Defs'
    slot = 'Silmaril.Languages.Python.Core.Closure.Executor.ClassNew.Defs'
    preamble = replay['PREAMBLE'].replace('module\n', f'module\nimport {mod}\nimport {slot}\n', 1)
    preamble = preamble.replace('meta import Lean.Data.Json', f'meta import {mod}\nmeta import {slot}\nmeta import Lean.Data.Json', 1)
    rows = replay['run_batch'](repo, preamble + common + previous + LEAN, snippets)
    expected = json.loads(json.dumps(expected))
    assert rows.keys() == expected.keys()
    for label in rows:
        assert rows[label] == expected[label], (label, rows[label], expected[label])
    args.output.write_text(json.dumps({'stock': expected, 'lean': rows}, indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} live prepare, binding, failure and refusal comparisons')


if __name__ == '__main__':
    main()
