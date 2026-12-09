#!/usr/bin/env python3
"""Compare the checked returned-object init boundary with CPython 3.13.5."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import runpy
import sys

LEAN = r'''
private def sameResult : Value → Value → Bool
  | .linkedClass left, .linkedClass right => left.identity == right.identity
  | .int left, .int right => left == right
  | _, _ => false

private def compareInit (label : String) (retained : Source.Module) (source : PreparedClass.LocatedBody)
    (profile : String) : IO Unit := do
  let emit (value : Json) := IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", value)]).compress)
  if profile == "metaclass_refusal" then
    emit (toJson (match compile retained with | .ok _ => false | .error _ => true))
    return
  if profile == "user_base_refusal" then
    emit (toJson (PreparedClass.check? source).isNone)
    return
  let .ok compiled := compile retained | throw (IO.userError s!"retained compile {label}")
  let seed := Seeded.linkedClassSeed ⟨[], [("type", .stockTypeClass)]⟩ (Core.Text.ofString "fixture")
  let (_, state) := Run.runPrefix compiled.table 4096 (.ready (Seeded.callbackSession seed .empty) compiled.instructions)
  let .finished reached .normal := state | throw (IO.userError "retained class run")
  let globals : GlobalLookup := fun key => if key == "C" then some (.int 13) else reached.globals key
  let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  let some header := PreparedClass.checkHeader? source | throw (IO.userError "header check")
  let some plan := PreparedClass.check? source | throw (IO.userError "body check")
  let .reached prepared invocation object := (Core.Closure.Executor.ClassPrepare.run compiled.table globals .stock frame header 4096 reached.heap).2
    | throw (IO.userError "prepare did not return a dictionary")
  let input := Input.ofPrepared invocation object
  let bodyGlobals : GlobalLookup := fun key => if key == "prepared" then some (.dictionary object) else globals key
  let .ok (.dictionary sameObject) bodyHeap := Core.Closure.Executor.evalPreparedClassBody .ordinary bodyGlobals frame prepared
    (.global "prepared") plan | throw (IO.userError "body did not finish")
  unless sameObject == object do throw (IO.userError "body substituted a namespace")
  let .returned before allocated _ := (Core.Closure.Executor.ClassNew.run compiled.table globals frame input 4096 bodyHeap).2
    | throw (IO.userError "new did not return")
  let run := fun fuel => Core.Closure.Executor.ClassInit.run compiled.table globals frame input allocated fuel before
  let (events, outcome) := run 4096
  let (after, error, route) ← match outcome with
    | .failed after (.defined error) => pure (after, runtimeView error, Json.null)
    | .failed after .unsupportedClass => pure (after, toJson "profile refusal", Json.null)
    | .pending (.faulted after _ .unsupportedClass) => do
      unless ["mro_refusal", "nonatomic_refusal"].contains profile do throw (IO.userError "unexpected attribute refusal")
      let target := if profile == "mro_refusal" then "mro" else "other"
      let reachesStore := (List.range 64).any fun fuel => match (run fuel).2 with
        | .pending (.running _ _ (.mutate (.storeAttribute _ field _) _) _) => field == target
        | _ => false
      unless reachesStore do throw (IO.userError "did not reach the unsupported store")
      pure (after, toJson "class attribute refusal", Json.null)
    | .completed after returned route => do
      unless sameResult returned allocated do throw (IO.userError "init substituted result")
      let name := match route with | .initialized => "initialized" | .skippedForeign => "foreign"
      pure (after, Json.null, toJson name)
    | _ => throw (IO.userError s!"unexpected init state {label}")
  let some (.int 13) := after.lookupGlobal globals "C" | throw (IO.userError "published destination")
  if ["before_entry", "foreign", "missing_init", "unknown_route"].contains profile then
    unless events.isEmpty && before.next == after.next do throw (IO.userError "early call or allocation")
  else
    let .enter (.function fn) :: _ := events | throw (IO.userError "ordinary init not entered")
    let some (.initialize hook) := input.selected.hooks.find? (·.kind == .initialize) | throw (IO.userError "missing init")
    unless hook.function.code == fn.code do throw (IO.userError "wrong init row")
    let expected := if hook.keywordCollector.isSome then 1 else 0
    unless after.next == before.next + expected do throw (IO.userError "wrong collector allocation")
  let seen ← match after.lookupGlobal globals "seen_kw" with
    | some (.dictionary id) => orderedView <$> liveEntries after id
    | none => pure Json.null
    | _ => throw (IO.userError "wrong seen collector")
  let escaped := after.lookupGlobal globals "observed"
  if let some value := escaped then
    unless sameResult value allocated do throw (IO.userError "incorrect receiver identity")
  let (copied, readC) ← match allocated with
    | .linkedClass cls => do
      let some live := Core.Closure.Class.Heap.liveClassDefinition after cls | throw (IO.userError "class identity lost")
      let some ns := live.copiedNamespace | throw (IO.userError "missing copy")
      let readC ← match Core.Closure.Class.readAttribute after allocated "c" with
        | .ok (.int n) => do
          let .ok (.bool true) := Core.Closure.Class.Observation.eval
            (fun _ => some allocated) after (.equalField "old_alias" "c" (.int n))
            | throw (IO.userError "module observation did not read via the saved alias")
          pure (toJson n)
        | .error (.defined _) => pure Json.null
        | _ => throw (IO.userError "unexpected class read")
      pure (Json.mkObj [("qualname", toJson (text ns.qualname)), ("entries", orderedView ns.ownedEntries)], readC)
    | _ => pure (Json.null, Json.null)
  let marker := match after.lookupGlobal globals "marker" with | some (.int n) => toJson n | _ => Json.null
  emit (Json.mkObj [("error", error), ("route", route), ("marker", marker), ("escaped", toJson escaped.isSome),
    ("seen", seen), ("space", orderedView (← liveEntries after object)), ("copy", copied), ("read_c", readC)])
'''


class Cutoff(Exception):
    pass


def stock(retained, source, profile, copied_view):
    env = {'__name__': 'fixture', 'C': 13}
    if profile != 'fixture':
        exec(compile(retained, '<retained>', 'exec'), env)
    metaclass = env.get('M2')
    reached = {}

    def trace(frame, event, arg):
        nonlocal metaclass
        name = frame.f_code.co_qualname
        if (name, event) == ('M2.__prepare__', 'return'):
            if metaclass is None:
                metaclass = env['M2']
            reached['prepare'] = (arg, frame.f_locals['kwargs'])
        if (name, event) == ('M2.__new__', 'return'):
            f = frame.f_locals
            reached['new'] = (arg, f['kwargs'])
        if name == 'M2.__init__':
            f = frame.f_locals
            if event == 'call':
                result, new_kw = reached['new']
                assert f['self'] is result and type(result) is metaclass and env['C'] == 13
                assert f['name'] == 'C' and f['bases'] == () and f['classdict'] is reached['prepare'][0]
                raw = vars(metaclass)['__init__']
                assert frame.f_code is raw.__code__ and raw.__get__(result, metaclass).__self__ is result
                if 'kwargs' in f:
                    assert f['kwargs'] is not new_kw and f['kwargs'] is not reached['prepare'][1]
                reached['init'] = True
            if profile in ('mro_refusal', 'nonatomic_refusal') and event == 'line':
                field = 'mro' if profile == 'mro_refusal' else 'other'
                if retained.splitlines()[frame.f_lineno - 1].strip().startswith(f'self.{field} = '):
                    assert f['self'].c == 3 and 'c' not in f['classdict'] and env['C'] == 13
                    raise Cutoff
        return trace

    out = dict(error=None, route=None)
    sys.settrace(trace)
    try:
        exec(compile(source, '<statement>', 'exec'), env)
    except Cutoff:
        out['error'] = 'class attribute refusal'
    except (AssertionError, TypeError, NameError) as exc:
        assert env['C'] == 13
        out['error'] = [type(exc).__name__, str(exc)]
    else:
        value = env['C']
        assert value is reached['new'][0]
        if type(value) is metaclass:
            out['route'] = 'initialized' if 'init' in reached else 'stock init'
        elif type(value) is int:
            assert 'init' not in reached
            out['route'] = 'foreign'
        else:
            assert type(value) is dict and 'init' not in reached
            out['route'] = 'foreign dict'
    finally:
        sys.settrace(None)
    value = reached['new'][0]
    if 'observed' in env:
        assert env['observed'] is value
    init_kw = env.get('seen_kw')
    return out | dict(marker=env.get('marker'), escaped='observed' in env,
                      seen=None if init_kw is None else list(init_kw.items()),
                      space=list(reached['prepare'][0].items()), copy=copied_view(value) if type(value) is metaclass else None,
                      read_c=getattr(value, 'c', None) if type(value) is metaclass else None)


def retained(init, new='return type.__new__(cls, name, bases, classdict)',
             prepare='return {"a": 1}', init_formals='self, name, bases, classdict, **kwargs',
             new_formals='cls, name, bases, classdict, **kwargs'):
    def hook(name, args, body):
        return f' def {name}({args}):\n' + ''.join('  ' + line + '\n' for line in body.splitlines())
    return ('class M2(type):\n' + hook('__prepare__', 'label, parents, **kwargs', prepare) + hook('__new__', new_formals, new) +
            ('' if init is None else hook('__init__', init_formals, init)))


def stock_refusal(body, source, label):
    env = {'__name__': 'fixture'}
    exec(compile(body, '<retained>', 'exec'), env)
    exec(compile(source, '<statement>', 'exec'), env)
    cls = env['C']
    if label == 'custom_setattr_source_refusal':
        assert env['effects'] == [('c', 3)] and 'c' not in vars(cls)
        return {'effects': env['effects'], 'owned': False}
    if label == 'metaclass_data_descriptor_source_refusal':
        assert cls.c == 7 and 'c' not in vars(cls) and env['effects'] == [3]
        return {'effects': env['effects'], 'owned': False, 'read_c': cls.c}
    assert env['Base'].c == 7 and vars(cls)['c'] == 3
    return {'base_c': env['Base'].c, 'owned_c': vars(cls)['c']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    bridge = runpy.run_path(str(repo / 'scripts/check-python-prepared-class.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    quote = emitter['quote']
    pin = (args.corpus / 'tests/python/programs/original/k-python/programs/testclasses3.py').read_bytes()
    assert hashlib.sha256(pin).hexdigest() == 'ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b'
    prefix, exact = (b''.join(pin.splitlines(keepends=True)[:n]) for n in (24, 26))
    assert hashlib.sha256(prefix).hexdigest() == '0affa341dfdff17bb67a2da3e57a20014b7fbb44f37cf58e0c30f010659b3f8f'
    assert hashlib.sha256(exact).hexdigest() == 'bb50a5887e12a1828be6c49e00471096b7151e74898979fb56bb665b2623eef9'
    stmt = 'class C(metaclass=M2, x=5): pass'
    no_kw = 'class C(metaclass=M2): pass'
    cases = {
        'unchanged_fixture_staged_init_and_alias_read': (prefix.decode('ascii'), pin.decode('ascii'), 'fixture'),
        'owned_replacement_alias_and_read_before_store': (retained(
            'global observed\nobserved = self\nself.c = 3\nobserved.c = 5\nself.d = observed.c',
            prepare='return {"c": 1}'), stmt, 'normal'),
        'rhs_failure_precedes_receiver_lookup': (retained('absent.c = missing'), stmt, 'normal'),
        'receiver_failure_after_rhs': (retained('absent.c = 7'), stmt, 'normal'),
        'owned_effect_survives_later_assertion': (retained(
            'global observed\nobserved = self\nself.c = 3\nassert False'), stmt, 'normal'),
        'inherited_stock_mro_refused_after_store': (retained('self.c = 3\nself.mro = 5'), stmt, 'mro_refusal'),
        'reference_write_refused_after_store': (retained('self.c = 3\nself.other = classdict'), stmt, 'nonatomic_refusal'),
        'custom_setattr_source_refusal': ('effects = []\nclass M2(type):\n def __setattr__(self, field, value):\n'
            '  effects.append((field, value))\n def __init__(self, name, bases, space): self.c = 3\n', no_kw, 'metaclass_refusal'),
        'metaclass_data_descriptor_source_refusal': ('effects = []\nclass M2(type):\n @property\n def c(self): return 7\n'
            ' @c.setter\n def c(self, value): effects.append(value)\n def __init__(self, name, bases, space): self.c = 3\n',
            no_kw, 'metaclass_refusal'),
        'inherited_user_name_outside_profile': ('class Base: c = 7\n' + retained('self.c = 3'),
            'class C(Base, metaclass=M2): pass', 'user_base_refusal'),
        'live_receiver_alias_and_original_keywords': (retained(
            'global observed, seen_kw\nobserved = self\nassert kwargs["x"] == 5\nassert classdict["b"] == 2\n'
            'assert classdict["x"] == 19\nclassdict["late"] = 9\nkwargs["z"] = 3\nseen_kw = kwargs',
            'global M2\nM2 = 17\nkwargs["x"] = 21\nclassdict["b"] = 2\nreturn type.__new__(cls, name, bases, classdict)',
            'kwargs["x"] = 19\nreturn kwargs'), 'class C(y=9, metaclass=M2, x=5): pass', 'normal'),
        'implicit_none_without_collector': (retained('pass', init_formals='self, name, bases, classdict'), no_kw, 'normal'),
        'non_none_keeps_reached_effects_and_alias': (retained(
            'global marker, observed\nmarker = 8\nobserved = self\nclassdict["late"] = 9\nreturn 7'), stmt, 'normal'),
        'body_error_precedes_return_check': (retained('classdict["late"] = 9\nassert False\nreturn 7'), stmt, 'normal'),
        'foreign_scalar_skips_init': (retained('assert False', 'classdict["b"] = 2\nreturn 7'), stmt, 'foreign'),
        'missing_live_init_fallback_refused': (retained(None), no_kw, 'missing_init'),
        'unknown_return_route_refused': (retained('assert False', 'return classdict'), stmt, 'unknown_route'),
        'duplicate_keyword_before_hook': (retained('assert False', 'return type.__new__(cls, title, parents, classdict)',
             new_formals='cls, title, parents, classdict, **kwargs'), 'class C(metaclass=M2, name=4): pass', 'before_entry'),
        'positional_only_keyword_passthrough': (retained('assert kwargs["name"] == 4',
             'return type.__new__(cls, title, parents, classdict)', init_formals='self, name, bases, classdict, /, **kwargs',
             new_formals='cls, title, parents, classdict, **kwargs'), 'class C(metaclass=M2, name=4): pass', 'normal'),
    }
    stock_rows, expected, snippets = {}, {}, []
    for i, (label, (body, source, profile)) in enumerate(cases.items()):
        if profile in ('metaclass_refusal', 'user_base_refusal'):
            stock_rows[label] = stock_refusal(body, source, label)
            expected[label] = True
        else:
            observed = stock_rows[label] = stock(body, source, profile, bridge['copied_view'])
            if profile in ('missing_init', 'unknown_route'):
                assert observed['route'] == ('stock init' if profile == 'missing_init' else 'foreign dict')
                expected[label] = observed | dict(error='profile refusal', route=None)
            else:
                expected[label] = observed
        _, marker, tail = emitter['emit'](ast.parse(body), body).partition('public def pythonSource')
        assert marker
        located = emitter['located_class_body'](ast.parse(source), 'C')
        snippets.append(f'section\nopen Source\nprivate def retainedInit_{i}' + tail.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval compareInit {quote(label)} retainedInit_{i} {located} {quote(profile)}\nend\n')
    modules = ['Silmaril.Languages.Python.Compile.ModuleEntry.Functions.PreparedClass.Defs',
               'Silmaril.Languages.Python.Core.Closure.Executor.ClassInit.Defs']
    preamble = replay['PREAMBLE'].replace('module\n', 'module\n' + ''.join(f'import {m}\n' for m in modules), 1)
    preamble = preamble.replace('meta import Lean.Data.Json', ''.join(f'meta import {m}\n' for m in modules) + 'meta import Lean.Data.Json', 1)
    rows = replay['run_batch'](repo, preamble + common + bridge['LEAN'] + LEAN, snippets)
    expected = json.loads(json.dumps(expected))
    assert rows.keys() == expected.keys()
    for label in rows:
        assert rows[label] == expected[label], (label, rows[label], expected[label])
    args.output.write_text(json.dumps({'stock': stock_rows, 'lean': rows}, indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} live init, class-owned stores, alias, failure, and refusal comparisons')


if __name__ == '__main__':
    main()
