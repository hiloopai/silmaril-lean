#!/usr/bin/env python3
"""Run the checked class statement through both module-entry runners."""
import argparse
import ast
import builtins
import hashlib
import json
from pathlib import Path
import runpy
import sys

LEAN = r'''
private def statementView (heap : Heap) (lookup : String → Option Value) (error : Json) : IO Json := do
  let classView (saved : Core.Closure.LinkedClass) : IO Json := do
    let some live := Core.Closure.Class.Heap.liveClassDefinition heap saved | throw (IO.userError "lost class identity")
    let some copy := live.copiedNamespace | throw (IO.userError "missing class copy")
    pure (Json.mkObj [("qualname", toJson (text copy.qualname)), ("entries", orderedView copy.ownedEntries)])
  let destination ← match lookup "C" with
    | some (.int n) => pure (toJson n)
    | some (.linkedClass cls) => classView cls
    | _ => pure Json.null
  let escapedClass ← match lookup "escaped_class" with
    | some (.linkedClass cls) => classView cls
    | _ => pure Json.null
  let same := match lookup "C", lookup "escaped_class" with
    | some (.linkedClass cls), some (.linkedClass saved) => cls.identity == saved.identity
    | _, _ => false
  let space ← match lookup "escaped_ns" with
    | some (.dictionary id) => orderedView <$> liveEntries heap id
    | _ => pure Json.null
  let marker := match lookup "marker" with | some (.int n) => toJson n | _ => Json.null
  return Json.mkObj [("error", error), ("destination", destination), ("escaped_class", escapedClass),
    ("alias_same", toJson same), ("namespace", space), ("marker", marker)]

private def checkStatement (label profile : String) (source : Source.Module) (expectedHooks : List String) : IO Unit := do
  let emit (value : Json) := IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", value)]).compress)
  if profile == "compile_refusal" then
    emit (toJson (match compile source with | .error _ => true | .ok _ => false))
    return
  let .ok compiled := compile source | throw (IO.userError s!"statement compile: {label}")
  unless compiled.instructions.any (fun | .preparedClass _ => true | _ => false) do
    throw (IO.userError "not the composed instruction")
  let stock := (Seeded.linkedClassSeed ⟨[], [("type", .stockTypeClass), ("object", .stockObjectClass)]⟩
    (Core.Text.ofString "fixture")).bindGlobal "C" (.int 13)
  let space := if profile == "missing_builder" then
    { stock with builtins := stock.builtins.filter (·.1 != "__build_class__") } else stock
  let (events, state) := Run.runPrefix compiled.table 4096 (.ready (Seeded.callbackSession space .empty) compiled.instructions)
  let .finished reached completion := state | throw (IO.userError "module did not finish")
  let ordinaryError := match completion with
    | .normal => Json.null
    | .raised error => runtimeView error
    | .assertionError => errorView (.empty .assertionError)
    | .scalarProfile | .executorFault _ => toJson "profile refusal"
    | error => toJson (reprStr error)
  let hookNames : List (Nat × String) := match reached.globals "M2" with
    | some (.linkedClass cls) => cls.hooks.map fun hook => match hook with
        | .prepare fn => (fn.function.code.key, "__prepare__")
        | .staticNew wrapper => (wrapper.wrapped.function.code.key, "__new__")
        | .initialize fn => (fn.function.code.key, "__init__")
    | _ => []
  let hooks := events.filterMap fun event => match event with
    | .enter (.function fn) => hookNames.lookup fn.code.key
    | _ => none
  unless hooks == expectedHooks do throw (IO.userError s!"wrong hook sequence at {label}: {hooks}")
  if profile == "header_effect" || profile == "missing_builder" then
    unless reached.heap.next == (if profile == "header_effect" then 1 else 0) do
      throw (IO.userError "header operand repeated, omitted or evaluated too early")
  let ordinary ← statementView reached.heap reached.globals ordinaryError
  let key := Core.Closure.Class.attributeKey
  let captured := Core.Closure.namespaceDictionaryData (if profile == "missing_builder" then [] else
    [(key "__build_class__", .buildClass)])
  let (identity, seededHeap) := Heap.empty.allocate captured
  let seeded := Seeded.runWithFrameBuiltins stock compiled seededHeap ⟨identity.address⟩
  let seededError := match seeded.completion with
    | .ok () => Json.null
    | .error (.raised (.runtime error)) => runtimeView error
    | .error (.raised error) => error.handlerInstance?.elim (toJson (reprStr error)) errorView
    | .error .unsupported => toJson "profile refusal"
    | .error other => toJson (reprStr other)
  if profile == "header_effect" || profile == "missing_builder" then
    unless seeded.heap.next == reached.heap.next + 1 do throw (IO.userError "captured builder header reached different effects")
  let seededView ← statementView seeded.heap (fun n => (seeded.residual.lookupGlobal n).bind Seeded.ordinaryValue?) seededError
  emit (Json.mkObj [("ordinary", ordinary), ("seeded", seededView)])
'''


class RefusedStore(Exception):
    pass


def oracle(source, profile, copied_view):
    env = {'__name__': 'fixture', 'C': 13, '__builtins__': dict(vars(builtins))}
    if profile == 'missing_builder':
        del env['__builtins__']['__build_class__']
    entered = []
    def trace(frame, event, arg):
        if frame.f_code.co_qualname in ('M2.__prepare__', 'M2.__new__', 'M2.__init__'):
            if event == 'call':
                assert env['C'] == 13
                entered.append(frame.f_code.co_name)
            if profile == 'store_refusal' and event == 'line' and source.splitlines()[frame.f_lineno - 1].strip() == 'self.mro = 5':
                assert frame.f_locals['self'].c == 3
                raise RefusedStore
        return trace
    sys.settrace(trace)
    try:
        exec(compile(source, '<pin-or-control>', 'exec'), env)
        error = None
    except RefusedStore:
        error = 'profile refusal'
    except (AssertionError, NameError, TypeError) as exc:
        error = [type(exc).__name__, str(exc)]
    finally:
        sys.settrace(None)
    dest, escaped = env['C'], env.get('escaped_class')
    space = env.get('escaped_ns')
    def view(value):
        return copied_view(value) if isinstance(value, type) else value
    return dict(error=error, destination=view(dest), escaped_class=view(escaped),
                alias_same=isinstance(dest, type) and dest is escaped,
                namespace=None if space is None else list(space.items()), marker=env.get('marker')), entered


def make(prepare='global escaped_ns\nescaped_ns = kw\nreturn kw',
         new='return type.__new__(cls, name, bases, space)', init='self.c = 3',
         tail='class C(metaclass=M2, x=5): pass\n'):
    def hook(name, parameters, body):
        return f' def {name}({parameters}):\n' + ''.join('  ' + line + '\n' for line in body.splitlines())
    return ('class M2(type):\n' + hook('__prepare__', 'name, bases, **kw', prepare) +
            hook('__new__', 'cls, name, bases, space, **kw', new) + hook('__init__', 'self, name, bases, space, **kw', init) + tail)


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
    pin = (args.corpus / 'tests/python/programs/original/k-python/programs/testclasses3.py').read_bytes()
    assert hashlib.sha256(pin).hexdigest() == 'ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b'
    pin = pin.decode('ascii')
    assert pin.endswith('assert C.c == 3\n')
    escaped = 'global escaped_class\nescaped_class = self\nself.c = 3\nspace["late"] = 9'
    cases = {
        'unchanged_full': (pin, 'normal'),
        'final_assertion_is_executed': (pin.removesuffix('assert C.c == 3\n') + 'assert C.c == 4\n', 'normal'),
        'publish_after_hook_writes': (make(init=escaped + '\nglobal C\nC = 17',
            tail='class C(metaclass=M2, x=5): pass\nassert C.c == 3\n'), 'normal'),
        'foreign_scalar_published_without_init': (make(new='return 7', init='assert False',
            tail='class C(metaclass=M2, x=5): pass\nassert C == 7\n'), 'normal'),
        'prepare_failure_no_body_or_later_hooks': (make(prepare='global marker\nmarker = 8\nassert False'), 'normal'),
        'body_failure_keeps_namespace_and_no_publication': (make(
            tail='class C(metaclass=M2, x=5):\n a = 1\n b = missing\n'), 'normal'),
        'new_failure_keeps_namespace_and_skips_init': (make(new='space["b"] = 2\nassert False'), 'normal'),
        'non_none_init_keeps_aliases_and_prior_destination': (make(init=escaped + '\nreturn 7'), 'normal'),
        'init_failure_preserves_hook_write_to_destination': (make(init=escaped + '\nglobal C\nC = 17\nassert False'), 'normal'),
        'faulting_init_keeps_reached_effects': (make(init=escaped + '\nself.mro = 5'), 'store_refusal'),
        'missing_builder_before_operand': ('class C(metaclass=M, x=object()): pass\n', 'missing_builder'),
        'header_effect_before_late_name_error': ('class C(metaclass=7, x=object(), y=missing): pass\n', 'header_effect'),
        'refuse_expanded_keywords': (make(tail='class C(metaclass=M2, **{}): pass\n'), 'compile_refusal'),
        'refuse_body_function': (make(tail='class C(metaclass=M2, x=5):\n def f(self): pass\n'), 'compile_refusal'),
    }
    expected, stock_results, snippets = {}, {}, []
    for i, (label, (source, profile)) in enumerate(cases.items()):
        if profile == 'compile_refusal':
            entered = []
            expected[label] = True
        else:
            result, entered = oracle(source, profile, bridge['copied_view'])
            stock_results[label] = dict(result=result, entered=entered)
            expected[label] = dict(ordinary=result, seeded=result)
        _, marker, tail = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        quote = emitter['quote']
        hooks = emitter['lean_list'](map(quote, entered))
        snippets.append(f'section\nopen Source\nprivate def statement_{i}' + tail.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval checkStatement {quote(label)} {quote(profile)} statement_{i} {hooks}\nend\n')
    modules = ['Silmaril.Languages.Python.Compile.ModuleEntry.Functions.PreparedClass.Defs',
               'Silmaril.Languages.Python.Core.Closure.Executor.ClassNew.Defs']
    preamble = replay['PREAMBLE'].replace('module\n', 'module\n' + ''.join(f'import {m}\n' for m in modules), 1)
    preamble = preamble.replace('meta import Lean.Data.Json', ''.join(f'meta import {m}\n' for m in modules) + 'meta import Lean.Data.Json', 1)
    rows = replay['run_batch'](repo, preamble + common + bridge['LEAN'] + LEAN, snippets)
    expected = json.loads(json.dumps(expected))
    assert rows.keys() == expected.keys()
    for name in rows:
        assert rows[name] == expected[name], (name, rows[name], expected[name])
    args.output.write_text(json.dumps({'stock': stock_results, 'lean': rows}, indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} module-entry class statement comparisons and refusals (Ordinary and Seeded)')


if __name__ == '__main__':
    main()
