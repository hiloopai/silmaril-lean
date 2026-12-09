#!/usr/bin/env python3
"""Compare live custom allocation slots and reached returns against CPython 3.13.5."""
import argparse
import ast
import json
from pathlib import Path
import runpy
import sys

LEAN = r'''
private def compareNew (label : String) (retained : Source.Module) (source : PreparedClass.LocatedBody)
    (profile : String) : IO Unit := do
  let emit (value : Json) := IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", value)]).compress)
  if profile == "source_refusal" then
    emit (toJson (match compile retained with | .ok _ => false | .error _ => true))
    return
  let .ok compiled := compile retained | throw (IO.userError s!"retained compile {label}")
  let seed := Seeded.linkedClassSeed ⟨[], [("type", .stockTypeClass)]⟩ (Core.Text.ofString "fixture")
  let (_, state) := Run.runPrefix compiled.table 4096 (.ready (Seeded.callbackSession seed .empty) compiled.instructions)
  let .finished reached .normal := state | throw (IO.userError "retained class run")
  let some (.linkedClass selected) := reached.globals "M2" | throw (IO.userError "metaclass")
  let globals : GlobalLookup := fun key => match key with
    | "Alias" => some (.linkedClass selected)
    | "C" => some (.int 13)
    | _ => reached.globals key
  let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  let some header := PreparedClass.checkHeader? source | throw (IO.userError "header check")
  let some plan := PreparedClass.check? source | throw (IO.userError "body check")
  let .reached prepared invocation object := (Core.Closure.Executor.ClassPrepare.run compiled.table globals .stock frame header 4096 reached.heap).2
    | throw (IO.userError "prepare did not return a dictionary")
  let input := Input.ofPrepared invocation object
  let bodyGlobals : GlobalLookup := fun key => if key == "prepared" then some (.dictionary object) else globals key
  let .ok (.dictionary sameObject) before := Core.Closure.Executor.evalPreparedClassBody .ordinary bodyGlobals frame prepared
    (.global "prepared") plan | throw (IO.userError "body did not finish")
  unless sameObject == object do throw (IO.userError "body substituted a namespace")
  let (events, outcome) := Core.Closure.Executor.ClassNew.run compiled.table globals frame input 4096 before
  let (after, error, route, value) ← match outcome with
    | .failed after (.defined error) => pure (after, runtimeView error, Json.null, Json.null)
    | .failed after .unsupportedClass => pure (after, toJson "profile refusal", Json.null, Json.null)
    | .returned after value route => do
      let name := match route with
        | .exactMetaclass => "needs init"
        | .foreignScalar => "foreign scalar"
        | .unchecked => "unchecked"
      let value ← match value with
        | .int n => pure (toJson n)
        | .dictionary dict => orderedView <$> liveEntries after dict
        | _ => throw (IO.userError "unexpected result")
      pure (after, Json.null, toJson name, value)
    | _ => throw (IO.userError s!"unexpected slot status {label}")
  let some (.int 13) := after.lookupGlobal globals "C" | throw (IO.userError "published class destination")
  let marker := match after.lookupGlobal globals "marker" with | some (.int n) => toJson n | _ => Json.null
  let rebound := match after.lookupGlobal globals "M2" with | some (.int 13) => true | _ => false
  if profile == "before_entry" || profile == "missing_slot" then
    unless events.isEmpty && after.next == before.next do throw (IO.userError "early call or allocation")
  else
    let .enter (.function entered) :: _ := events | throw (IO.userError "ordinary call not entered")
    let some (.staticNew wrapper) := selected.hooks.find? (·.kind == .allocate) | throw (IO.userError "missing wrapper")
    unless entered.code == wrapper.wrapped.function.code do throw (IO.userError "wrong slot row")
  emit (Json.mkObj [("error", error), ("route", route), ("result", value), ("marker", marker),
    ("rebound", toJson rebound), ("space", orderedView (← liveEntries after object))])
'''


def stock(retained, source):
    env = {'__name__': 'fixture', 'C': 13}
    exec(compile(retained, '<retained>', 'exec'), env)
    cls = env['M2']
    env['Alias'] = cls
    body, slots, prepare = [], [], []

    def trace(frame, event, arg):
        name = frame.f_code.co_qualname
        if name == 'M2.__prepare__' and event == 'return':
            prepare.append(arg)
        if name == 'C' and event == 'return':
            assert frame.f_locals is prepare[0]
            body.append(frame.f_locals)
        if name == 'M2.__new__' and event == 'call':
            args = frame.f_locals
            assert args['cls'] is cls and args['name'] == 'C' and args['bases'] == ()
            assert args['space'] is body[0] and env['C'] == 13
            slots.append(frame)
        if name == 'M2.__init__' and event == 'call' and slots:
            raise AssertionError('controls with custom new do not return a class')
        return trace

    result = dict(error=None, route=None, result=None)
    sys.settrace(trace)
    try:
        exec(compile(source, '<statement>', 'exec'), env)
    except (AssertionError, TypeError) as exc:
        assert env['C'] == 13
        result['error'] = [type(exc).__name__, str(exc)]
    else:
        value = env['C']
        if type(value) is int:
            result.update(route='foreign scalar', result=value)
        elif type(value) is dict:
            result.update(route='unchecked', result=list(value.items()))
        else:
            assert type(value) is cls
            result.update(route='needs init')
    finally:
        sys.settrace(None)
    assert len(body) == 1 and len(slots) <= 1
    return result | dict(marker=env.get('marker'), rebound=type(env['M2']) is int, space=list(body[0].items()))


def metaclass(body=None, formals='cls, name, bases, space, **kw', prepare='return {"a": 1}', extra=''):
    def indent(text):
        return ''.join('  ' + line + '\n' for line in text.splitlines())
    return ('class M2(type):\n def __prepare__(label, parents, **kw):\n' + indent(prepare) +
            ('' if body is None else f' def __new__({formals}):\n' + indent(body)) + extra)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    bridge = runpy.run_path(str(repo / 'scripts/check-python-prepared-class.py'))['LEAN']
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    quote = emitter['quote']
    stmt = 'class C(metaclass=Alias, x=5): pass'
    no_kw = 'class C(metaclass=Alias): pass'
    cases = {
        'global_rebound_during_prepare': (metaclass('assert cls == Alias\nassert kw["x"] == 5\nspace["b"] = 2\nreturn 7',
            prepare='global M2\nM2 = 13\nreturn {"a": 1}'), stmt, 'normal'),
        'original_order_and_independent_collectors': (metaclass('assert space["x"] == 19\nassert kw["x"] == 5\nkw["z"] = 7\nreturn kw',
            prepare='kw["x"] = 19\nreturn kw'), 'class C(y=9, metaclass=Alias, x=5): pass', 'normal'),
        'fixed_without_collector': (metaclass('return 7', 'cls, name, bases, space'), no_kw, 'normal'),
        'positional_only_name_collected': (metaclass('assert kw["name"] == 4\nreturn 7', 'cls, name, bases, space, /, **kw'),
            'class C(metaclass=Alias, name=4): pass', 'normal'),
        'defined_binding_failure_after_body': (metaclass('assert False', 'cls, name, bases, space, **kw'),
            'class C(metaclass=Alias, name=4): a = 9', 'before_entry'),
        'reached_writes_before_assertion': (metaclass('global marker\nmarker = 8\nspace["b"] = 2\nassert False'), stmt, 'normal'),
        'reached_writes_before_stock_copy_error': (metaclass('space["b"] = 2\nspace["__qualname__"] = 7\nreturn type.__new__(cls, name, bases, space)'),
            stmt, 'normal'),
        'inherited_stock_slot_refused': (metaclass(None, extra=' def __init__(self, name, bases, space): pass\n'), no_kw, 'missing_slot'),
        'slot_replacement_source_refused': (metaclass('return 7', extra='M2.__new__ = 7\n'), no_kw, 'source_refusal'),
    }
    stock_rows, expected, snippets = {}, {}, []
    for i, (label, (retained, statement, profile)) in enumerate(cases.items()):
        observed = stock_rows[label] = stock(retained, statement)
        if profile == 'source_refusal':
            assert observed['error'] == ['TypeError', "'int' object is not callable"]
            expected[label] = True
        elif profile == 'missing_slot':
            assert observed['route'] == 'needs init'
            expected[label] = observed | dict(error='profile refusal', route=None)
        else:
            expected[label] = observed
        _, marker, tail = emitter['emit'](ast.parse(retained), retained).partition('public def pythonSource')
        assert marker
        located = emitter['located_class_body'](ast.parse(statement), 'C')
        snippets.append(f'section\nopen Source\nprivate def retainedNew_{i}' + tail.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval compareNew {quote(label)} retainedNew_{i} {located} {quote(profile)}\nend\n')
    modules = ['Silmaril.Languages.Python.Compile.ModuleEntry.Functions.PreparedClass.Defs',
               'Silmaril.Languages.Python.Core.Closure.Executor.ClassNew.Defs']
    preamble = replay['PREAMBLE'].replace('module\n', 'module\n' + ''.join(f'import {m}\n' for m in modules), 1)
    preamble = preamble.replace('meta import Lean.Data.Json', ''.join(f'meta import {m}\n' for m in modules) + 'meta import Lean.Data.Json', 1)
    rows = replay['run_batch'](repo, preamble + common + bridge + LEAN, snippets)
    expected = json.loads(json.dumps(expected))
    assert rows.keys() == expected.keys()
    for label in rows:
        assert rows[label] == expected[label], (label, rows[label], expected[label])
    args.output.write_text(json.dumps({'stock': stock_rows, 'lean': rows}, indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} live allocation, reached error, and refusal comparisons')


if __name__ == '__main__':
    main()
