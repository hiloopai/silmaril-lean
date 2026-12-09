#!/usr/bin/env python3
"""Compare a separately entered class body and explicit new against CPython 3.13.5."""
import argparse
import ast
import builtins
import hashlib
import json
from pathlib import Path
import runpy
import sys

LEAN = r'''
open Core.Closure (Frame Failure LinkedClass CellId)
open Core.Closure.Executor (GlobalLookup)
open Core.Closure.Executor.ClassNew (Input)
open Core.Module.Dictionary (Entry NamespaceEntry Object)

private def bridgeText (s : String) : Value := .text (Core.Text.ofString s)

private def orderedView (entries : List NamespaceEntry) : Json := toJson (entries.map fun (key, value) =>
  let field := match key with | .text s => text s | _ => "<unsupported key>"
  let contents := match value with
    | .atom (.text s) => toJson (text s)
    | .atom (.int i) => toJson i
    | .atom (.bool b) => toJson b
    | .atom .none => Json.null
    | .emptyTuple => toJson ([] : List Json)
    | _ => toJson "<unsupported value>"
  (field, contents))

private def liveEntries (heap : Heap) (object : Object) : IO (List NamespaceEntry) :=
  (heap.namespaceDictionaryEntries? object).elim (throw (IO.userError "missing live dictionary")) pure

private def bridgeResult (label : String) (body newError before afterBody afterNew installed : Json) : IO Unit :=
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", Json.mkObj
    [("body_error", body), ("new_error", newError), ("before", before), ("after_body", afterBody),
      ("after_new", afterNew), ("installed", installed)])]).compress)

private def compareBridge (label : String) (retained : Source.Module) (source : PreparedClass.LocatedBody)
    (destination profile : String) (initial : List Entry) : IO Unit := do
  let checked := PreparedClass.check? source
  if profile == "reject" then
    IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", toJson checked.isNone)]).compress)
    return
  let some plan := checked | throw (IO.userError "source body profile rejected")
  let .ok compiled := compile retained | throw (IO.userError "retained prefix failed compile")
  let seed := Seeded.linkedClassSeed ⟨[], [("type", .stockTypeClass)]⟩ (Core.Text.ofString "fixture")
  let (_, state) := Run.runPrefix compiled.table 4096 (.ready (Seeded.callbackSession seed .empty) compiled.instructions)
  let .finished reached .normal := state | throw (IO.userError "retained prefix failed run")
  let some (.linkedClass metaclass) := reached.globals "M2" | throw (IO.userError "missing M2")
  let (object, heap, newInput) ← if profile == "fixture" then do
    let some header := PreparedClass.checkHeader? source | throw (IO.userError "header profile rejected")
    let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    let (_, outcome) := Core.Closure.Executor.ClassPrepare.run compiled.table reached.globals .stock frame header 4096 reached.heap
    let .reached after invocation object := outcome | throw (IO.userError "prepare did not return exact dict")
    unless invocation.binding.selected = metaclass do throw (IO.userError "wrong selected metaclass")
    pure (object, after, some (Input.ofPrepared invocation object))
  else
    let (object, heap) := reached.heap.materializeDictionary initial
    pure (object, heap, none)
  let before ← liveEntries heap object
  let globals : GlobalLookup := fun name =>
    if name == destination then some (.int 13)
    else if name == "namespace" || name == "alias" then some (.dictionary object)
    else if name == "bases" then some (.tuple [])
    else if name == "name" then some (bridgeText destination)
    else if name == "a" then some (.int 77)
    else if name == "__name__" then if profile == "missing_module" then none else some (bridgeText "fixture")
    else reached.globals name
  let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  let body := Core.Closure.Executor.evalPreparedClassBody .ordinary globals frame heap (.global "namespace") plan
  let unpublished := fun (after : Heap) => match after.lookupGlobal globals destination with
    | some (.int 13) => true
    | _ => false
  let unchanged := fun (after : Heap) => unpublished after && after.next == heap.next
  let (after, afterBody) ← match body with
    | .error (.defined error) after => do
      unless unchanged after do throw (IO.userError "body failure published or allocated")
      let entries ← liveEntries after object
      bridgeResult label (runtimeView error) Json.null (orderedView before) (orderedView entries) Json.null Json.null
      return
    | .ok (.dictionary readBack) after => do
      unless readBack == object && unchanged after do throw (IO.userError "body did not keep exact namespace")
      pure (after, ← liveEntries after readBack)
    | _ => throw (IO.userError "unexpected body completion")
  let store (heap : Heap) (key : String) (value : Value) : IO Heap := do
    let .ok update := Core.Closure.Executor.prepareItemStore heap (.dictionary object) (bridgeText key) value |
      throw (IO.userError "checked namespace alias write preparation")
    let .ok _ heap := Core.Closure.Executor.applyHeapUpdateWith .ordinary heap update |
      throw (IO.userError "checked namespace alias write")
    return heap
  let after ← if profile == "copy_error" then store after "__qualname__" (.int 7) else pure after
  let (afterNew, result, collectorCount) : Heap × Core.Closure.Result × Nat ← if let some input := newInput then do
    match Core.Closure.Executor.ClassNew.run compiled.table globals frame input 4096 after with
    | (.enter (.function entered) :: _, .returned heap value .exactMetaclass) =>
      let some (.staticNew wrapper) := metaclass.hooks.find? (·.kind == .allocate) | throw (IO.userError "missing new wrapper")
      unless entered.code == wrapper.wrapped.function.code do throw (IO.userError "wrong function from slot")
      pure (heap, .ok value, 1)
    | _ => throw (IO.userError "live custom new did not return a class requiring init")
  else
    let call : Core.Closure.Executor.ExplicitTypeNew ⟨0, 0, 0⟩ :=
      ⟨.global "type", .global "M2", .global "name", .global "bases", .global "alias"⟩
    match call.evalWith .ordinary globals frame after with
    | .ok value heap => pure (heap, .ok value, 0)
    | .error (.defined error) heap => pure (heap, .error error, 0)
    | .error _ _ => throw (IO.userError "unexpected copy refusal")
  let afterEntries ← liveEntries afterNew object
  let beforeJson := orderedView before
  let bodyJson := orderedView afterBody
  let newJson := orderedView afterEntries
  match result with
  | .error error =>
    unless unchanged afterNew do throw (IO.userError "copy failure published or allocated")
    bridgeResult label Json.null (runtimeView error) beforeJson bodyJson newJson Json.null
  | .ok (.linkedClass installed) => do
    unless unpublished afterNew && afterNew.next == heap.next + collectorCount + 1 do
      throw (IO.userError "expected one result allocation with no publication")
    let some copied := installed.copiedNamespace | throw (IO.userError "missing copied metadata")
    unless installed.metaclass == some metaclass.identity && !installed.attributes.any (fun (k, _) => k == "c") do
      throw (IO.userError "wrong metaclass or implicit init")
    let changed ← store afterNew "a" (.int 19)
    let changed ← store changed "__qualname__" (bridgeText "changed")
    let changedEntries ← liveEntries changed object
    let lookup := Core.Module.Dictionary.namespaceLookup changedEntries
    let key := Core.Closure.Class.Prepared.key
    unless lookup (key "a") == some (.atom (.int 19)) &&
        lookup (key "__qualname__") == some (.atom (key "changed")) &&
        Core.Closure.Class.Heap.liveClass changed installed do
      throw (IO.userError "copy mutated with input, or alias write was lost")
    let installedJson := Json.mkObj [("qualname", toJson (text copied.qualname)), ("entries", orderedView copied.entries)]
    bridgeResult label Json.null Json.null beforeJson bodyJson newJson installedJson
  | _ => throw (IO.userError "unexpected constructor result")
'''


def copied_view(cls):
    assert '__qualname__' not in vars(cls)
    generated = {'__dict__', '__weakref__', '__doc__'}
    return dict(qualname=cls.__qualname__, entries=[(k, v) for k, v in vars(cls).items() if k not in generated])


def stock_fixture(prefix):
    out = dict(body_error=None, new_error=None)
    keep = []

    def trace(frame, event, arg):
        if frame.f_code.co_filename != '<exact>' or event != 'return':
            return trace
        if frame.f_code.co_qualname == 'M2.__prepare__':
            assert type(arg) is dict
            keep.append(arg)
            out['before'] = list(arg.items())
        if frame.f_code.co_qualname == 'C':
            assert frame.f_locals is keep[0]
            out['after_body'] = list(frame.f_locals.items())
        if frame.f_code.co_qualname == 'M2.__new__':
            assert frame.f_locals['classdict'] is keep[0] and type(arg) is env['M2'] and not hasattr(arg, 'c')
            out['after_new'] = list(keep[0].items())
            out['installed'] = copied_view(arg)
        return trace

    env = {'__name__': 'fixture'}
    sys.settrace(trace)
    try:
        exec(compile(prefix, '<exact>', 'exec'), env)
    finally:
        sys.settrace(None)
    assert env['C'].c == 3
    keep[0]['a'] = 19
    keep[0]['__qualname__'] = 'changed'
    assert env['C'].a == 1 and env['C'].__qualname__ == 'C'
    return out


def stock_body(source, initial, profile):
    ns = initial.copy()
    out = dict(body_error=None, new_error=None, before=list(ns.items()), after_new=None, installed=None)

    class Audit(type):
        @classmethod
        def __prepare__(cls, *args, **kw):
            return ns

        def __new__(cls, name, bases, space):
            assert space is ns
            out['after_body'] = list(space.items())
            if profile == 'copy_error':
                space['__qualname__'] = 7
            out['after_new'] = list(space.items())
            return type.__new__(cls, name, bases, space)

    env = dict(Audit=Audit, K=13, a=77, __builtins__={k:v for k,v in vars(builtins).items() if k != '__name__'})
    if profile != 'missing_module':
        env['__name__'] = 'fixture'
    try:
        exec(compile(source, '<body>', 'exec'), env)
    except Exception as exc:
        assert env['K'] == 13
        if out['after_new'] is None:
            out['body_error'] = [type(exc).__name__, str(exc)]
            out['after_body'] = list(ns.items())
        else:
            out['new_error'] = [type(exc).__name__, str(exc)]
    else:
        assert type(env['K']) is Audit
        out['installed'] = copied_view(env['K'])
        ns['a'] = 19
        ns['__qualname__'] = 'changed'
        assert out['installed'] == copied_view(env['K'])
    return out


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('corpus', type=Path)
    cli.add_argument('output', type=Path)
    args = cli.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    quote = emitter['quote']
    pin = (args.corpus / 'tests/python/programs/original/k-python/programs/testclasses3.py').read_bytes()
    assert hashlib.sha256(pin).hexdigest() == 'ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b'
    lines = pin.splitlines(keepends=True)
    retained, exact = (b''.join(lines[:n]) for n in (24,26))
    assert hashlib.sha256(retained).hexdigest() == '0affa341dfdff17bb67a2da3e57a20014b7fbb44f37cf58e0c30f010659b3f8f'
    assert hashlib.sha256(exact).hexdigest() == 'bb50a5887e12a1828be6c49e00471096b7151e74898979fb56bb665b2623eef9'
    retained, exact = retained.decode('ascii'), exact.decode('ascii')
    _, marker, tail = emitter['emit'](ast.parse(retained, feature_version=(3,7)), retained).partition('public def pythonSource')
    assert marker
    prefix = 'section\nopen Source\nprivate def retainedPrefix' + tail.replace(' : Module ', ' : Source.Module ', 1) + '\nend\n'
    cases = {
        'unchanged_prefix26_body_and_live_new': (exact, 'C', {}, 'fixture'),
        'overwrite_order_and_local_lookup': ('\n\nclass K(metaclass=Audit):\n x = a\n a = 7\n y = a\n', 'K',
            {'__firstlineno__':123, 'a':1, '__name__':'local', '__static_attributes__':'old'}, 'normal'),
        'global_fallback_and_source_line': ('\n# offset\n\nclass K(metaclass=Audit):\n x = a\n', 'K', {}, 'normal'),
        'late_failure_skips_epilogue': ('class K(metaclass=Audit):\n x = a\n y = missing\n z = 7\n', 'K', {'a':1}, 'body_error'),
        'missing_module_before_stores': ('class K(metaclass=Audit): pass\n', 'K', {'a':1}, 'missing_module'),
        'bad_qualname_on_copy': ('class K(metaclass=Audit):\n x = a\n', 'K', {'a':1}, 'copy_error'),
        'reject_methods': ('class K(metaclass=Audit):\n def f(self): self.x = 1\n', 'K', {}, 'reject'),
        'reject_descriptors': ('class K(metaclass=Audit):\n x = Descriptor()\n', 'K', {}, 'reject'),
        'reject_decorator': ('@decorate\nclass K(metaclass=Audit): pass\n', 'K', {}, 'reject'),
    }
    snippets, expected = [], {}
    for label, (source, name, initial, profile) in cases.items():
        if profile == 'fixture':
            expected[label] = stock_fixture(source)
        elif profile == 'reject':
            expected[label] = True
        else:
            expected[label] = stock_body(source, initial, profile)
        located = emitter['located_class_body'](ast.parse(source, feature_version=(3,7)), name)
        def atom(v):
            return f'(.text (Core.Text.ofString {quote(v)}))' if isinstance(v, str) else f'(.int {v})'
        entries = '[' + ', '.join(f'({atom(k)}, {atom(v)})' for k,v in initial.items()) + ']'
        snippets.append('section\nopen Source\n' + f'#eval compareBridge {quote(label)} retainedPrefix {located} '
                        f'{quote(name)} {quote(profile)} {entries}\nend\n')
    class_module = 'Silmaril.Languages.Python.Compile.ModuleEntry.Functions.PreparedClass.Defs'
    slot_module = 'Silmaril.Languages.Python.Core.Closure.Executor.ClassNew.Defs'
    preamble = replay['PREAMBLE'].replace('module\n', f'module\nimport {class_module}\nimport {slot_module}\n', 1)
    preamble = preamble.replace('meta import Lean.Data.Json', f'meta import {class_module}\nmeta import {slot_module}\nmeta import Lean.Data.Json', 1)
    rows = replay['run_batch'](repo, preamble + common + LEAN + prefix, snippets)
    expected = json.loads(json.dumps(expected))
    assert rows.keys() == expected.keys()
    for label in rows:
        assert rows[label] == expected[label], (label, rows[label], expected[label])
    args.output.write_text(json.dumps({'stock':expected, 'lean':rows}, indent=2, sort_keys=True) + '\n')
    print('passed: qualified exact prefix bridge, five additional reached-dictionary cases, and three checker refusals')


if __name__ == '__main__':
    main()
