#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check terminal nullary calls with the module and frame providers separated."""

import argparse
from pathlib import Path
import ast, contextlib, hashlib, io, json, runpy, sys

root = Path(__file__).resolve().parents[1]
load = lambda name: runpy.run_path(str(root/'scripts'/name))
R = load('replay-python-legacy.py')
H = load('check-python-captured-class-hooks.py')
focused = load('check-python-fixed-keyword-collector.py')['namespaces']
pre = R['SUPPLEMENTAL'].split('private def result',1)[0]
lean = R['PREAMBLE'] + pre + r'''
private def label {scope : Source.Scope} : Instruction scope → String
  | .publish name _ => "publish:" ++ name
  | .call _ name _ => "call:" ++ name
  | .nestedCall _ name _ => "nestedCall:" ++ name
  | .assertCall _ => "assertCall"
  | .tryCalls _ => "tryCalls"
  | _ => "other"
private def view {source : Source.Module} (compiled : Compiled source) (space : Namespace) (captured : Bool) : Json :=
  let key name : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)
  let (obj, heap) := if captured then Core.Closure.Heap.empty.allocate
    (Core.Closure.namespaceDictionaryData [(key "__name__", .atom (.text (Core.Text.ofString "builtins"))),
      (key "__build_class__", .buildClass)]) else (⟨0⟩, Core.Closure.Heap.empty)
  let reached := if captured then Seeded.runWithFrameBuiltins space compiled heap ⟨obj.address⟩
    else Seeded.run space compiled heap
  Json.mkObj [("completion", toJson (reprStr reached.completion)),
    ("calls", toJson (reached.calls.map fun c => (c.callee, reprStr c.observation.result, reprStr c.observation.caught))),
    ("globals", toJson (reached.residual.moduleGlobals.map fun (n,v) => (n,reprStr v))),
    ("heap", toJson (reprStr (List.range reached.heap.next |>.map (fun i => reached.heap.contents i))))]
private def audit (tag : String) (src : Source.Module) : IO Unit := do
  let data := match compile src with
    | .error e => Json.mkObj [("compiler", toJson (reprStr e))]
    | .ok c => Json.mkObj (("instructions", toJson (c.instructions.map (fun i => label (scope := c.checked.tree.scope) i))) ::
      ([false,true].flatMap fun helpers => [false,true].map fun preamble =>
        let placement : Seeded.SeedPlacement := if preamble then .preamble else .builtin
        let profile := "stock" ++ (if helpers then "_helpers" else "") ++ (if preamble then "_preamble" else "_builtin")
        let space := if helpers then withHelpers placement else stock placement
        (profile, Json.mkObj [("projected", view c space false), ("captured", view c space true)])))
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''

def exc(e):
    return dict(kind=type(e).__name__, name=getattr(e, 'name', None), message=str(e))

def oracle(raw, tag, recipe, split):
    module = dict(recipe['__builtins__'])
    captured = {'__name__': 'builtins', '__build_class__': __build_class__} if split else module
    env = dict(recipe, __builtins__=module)
    code = compile(raw, tag, 'exec', dont_inherit=True)
    started, returned, faults = [], [], []
    def trace(frame, event, arg):
        if frame.f_code is code and event == 'call':
            assert frame.f_builtins is module
            env['__builtins__'] = captured
        if frame.f_code.co_filename == tag:
            if event == 'call' and frame.f_code is not code:
                assert frame.f_builtins is captured
                started.append(frame.f_code.co_qualname)
            if event == 'exception':
                faults.append(dict(frame=frame.f_code.co_qualname, line=frame.f_lineno,
                                   provider='module' if frame.f_code is code else 'function', **exc(arg[1])))
            if event == 'return' and frame.f_code is not code:
                returned.append(dict(frame=frame.f_code.co_qualname, line=frame.f_lineno, bound=sorted(frame.f_locals)))
        return trace
    failure = None
    stdout = io.StringIO()
    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        with contextlib.redirect_stdout(stdout):
            exec(code,env)
    except Exception as error:
        failure=exc(error)
    finally:
        sys.settrace(previous)
    return dict(failure=failure, entries=started, exits=returned, faults=faults,
                published=sorted(k for k in env if k not in recipe),
                scalars={k: env[k] for k in ('before', 'after', 'late', 'object')
                         if type(env.get(k)) is int}, stdout=stdout.getvalue())

UNBOUND = 'original/lambda-py/python-reference/scope/unbound-local.py'
OBJECT = 'original/lambda-py/python-reference/types/test_object_class.py'
PINS = {UNBOUND: 'f897f50cc399496cd68b8cd14463ed809b83a3a803c0f9dce59252bab85ccc16',
        OBJECT: 'b8bfecc2020e6a2380a2fa7d74f3c246e798f0afdc13d08f81a4face5669af5d'}
CONTROLS = {
    'direct-effects': b'''def f():
    global before, after
    before = 1
    v = object()
    after = 2
f()
late = 3
''',
    'callback-mismatch': b'''def f():
    global before
    before = 1
    print(y)
    y = 2
___assertRaises(UnboundLocalError, f)
late = 3
''',
    'callback-caught': b'''def f():
    global before
    before = 1
    object()
___assertRaises(NameError, f)
late = 3
''',
    'live-shadow': b'''def f():
    global before, object
    object = 7
    before = 1
    object()
f()
late = 3
''',
    'live-publication': b'''def make():
    return 5
object = make
def f():
    global before
    value = object()
    before = value
f()
late = 3
''',
}


def check(pin, lane, row, oracle):
    terminal = oracle['failure']
    completion, calls = row['completion'], row['calls']
    if terminal is None:
        assert completion == 'Except.ok ()', (pin, lane, completion)
    else:
        kind = terminal['kind']
        token = (f'nameError "{terminal["name"]}"' if kind == 'NameError' else
                 'notCallable' if kind == 'TypeError' else
                 'assertionError' if kind == 'AssertionError' else None)
        assert token and token in completion and 'ModuleFailure.raised' in completion, (pin, lane, completion, terminal)
    globals_ = dict(row['globals'])
    for name in ('before', 'after', 'late', 'object'):
        if name in oracle['scalars']:
            assert globals_[name].endswith(f'.Value.int {oracle["scalars"][name]}'), (pin, lane, globals_)
        elif name not in oracle['published']:
            assert name not in globals_, (pin, lane, globals_)
    if pin == UNBOUND:
        assert all(globals_[name].startswith('Silmaril.Languages.Python.Core.Module.SeededCall.Value.function')
                   for name in ('errorInOuter','errorInInner'))
        if lane == 'captured':
            assert oracle['entries'] == ['errorInOuter']
            assert [(f['frame'], f['line'],f['name']) for f in oracle['faults']] == [
                ('errorInOuter',2,'print'), ('<module>',13,'print')]
            assert len(calls)==1 and calls[0][0]=='___assertRaises' and 'nameError "print"' in calls[0][1][0]
            assert calls[0][1][1]=='none' and 'closureTupleData' not in row['heap']
        else:
            assert [name for name,_ in calls] == ['___assertRaises', '___assertRaises']
            assert all(fault in c[1] for (_, c), fault in zip(calls, ('unboundOwned', 'unboundCapture'), strict=True))
    if pin == OBJECT:
        assert globals_['test_object_class'].startswith('Silmaril.Languages.Python.Core.Module.SeededCall.Value.function')
        assert [name for name,_ in calls] == ['test_object_class']
        if lane == 'captured':
            assert oracle['entries'] == ['test_object_class']
            assert [(f['frame'],f['line'],f['name']) for f in oracle['faults']] == [
                ('test_object_class',3,'object'), ('<module>',41,'object')]
            assert 'nameError "object"' in calls[0][1][0] and 'Value.stockObject' not in row['heap']
            assert 'Value.linkedClass' not in row['heap']
    if pin == 'callback-caught' and lane == 'captured':
        assert len(calls)==1 and calls[0][0]=='___assertRaises' and 'nameError "object"' in calls[0][1][1]
    if pin in ('direct-effects','callback-mismatch','live-shadow','live-publication'):
        expected = '___assertRaises' if pin.startswith('callback-') else 'f'
        assert [name for name,_ in calls] == [expected], (pin, lane, calls)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--observe-only', action='store_true')
    args = parser.parse_args()
    recipes = H['recipes'](args.corpus)
    narrow = focused(args.corpus)[0]
    programs = {pin: (args.corpus/'tests/python/programs'/pin).read_bytes() for pin in PINS}
    assert {k: hashlib.sha256(v).hexdigest() for k,v in programs.items()} == PINS
    prog, observations = [], {}
    for i,(pin,raw) in enumerate((programs | CONTROLS).items()):
        text = raw.decode()
        _,mark,body=H['EMIT'](ast.parse(text),text).partition('public def pythonSource')
        assert mark
        prog.append(f'section\nopen Source\nprivate def p{i}'+body.replace(' : Module ',' : Source.Module ',1)+
                    f'\n#eval audit "{pin}" p{i}\nend\n')
        observations[pin] = dict(sha256=hashlib.sha256(raw).hexdigest(),
          projected={mask: oracle(raw,pin,r,False) for mask,r in recipes.items()},
          captured={mask: oracle(raw,pin,r,True) for mask,r in recipes.items()},
          focused={mask: oracle(raw,pin,r,False) for mask,r in narrow.items()})
    model = R['run_batch'](root,lean,prog)
    args.output.write_text(json.dumps(dict(lean=model, cpython=observations),indent=2)+'\n')
    if not args.observe_only:
        for pin, profiles in model.items():
            assert 'compiler' not in profiles, (pin, profiles)
            for mask in recipes:
                for lane in ('captured','projected'):
                    check(pin,lane,profiles[mask][lane],observations[pin][lane][mask])
    print(f'{len(programs)} exact whole pins; {len(CONTROLS)} controls; {len(recipes)} independent recipes in each stock lane')


if __name__ == '__main__':
    main()
