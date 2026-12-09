#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the bounded module-class slice against stock CPython 3.13.5."""
import argparse
import ast
import builtins
import dis
import inspect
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
    'testclasses8': '0f0bfe5db21c9e8a12f48797a627d86ecfa959794469c1ea1612c531d82eb39b',
    'testclasses9': '7492f493143c479e04adb23eb6405b4d1be6af8d23f8ab519e3b14e497a98abb',
    'testbools8': '7c7c858aff9404e9d49fbb471abcec1c5f13956a59f0efe41050f3c4e473e758',
}
NAMES = ['saved', 'M', 'N', 'M2', 'HookB', 'HookAlias', 'A', 'alias', 'B', 'C', 'D', 'before', 'after', 'marker', 'x', 'y']

LEAN = r'''
open Core.Closure (ClassIdentity ClassHierarchy Heap RuntimeError ExceptionInstance Value)
open Core.Module.SeededCall (Namespace)

private def text (value : Core.Text) : String :=
  String.ofList (value.points.map fun p => Char.ofNat p.toNat)

private def errorView (value : ExceptionInstance) : Json :=
  let kind := match value.classify with
    | .attributeError => "AttributeError"
    | .assertionError => "AssertionError"
    | .keyError => "KeyError"
    | .nameError => "NameError"
    | .typeError => "TypeError"
    | kind => reprStr kind
  toJson (kind, (value.stockStr?.map text).getD "<unrepresented>")

private def runtimeView (value : RuntimeError) : Json :=
  match value with
  | .missingBuildClass => toJson ("NameError", "__build_class__ not found")
  | .missingDictionaryKey (.text key) => toJson ("KeyError", text key)
  | _ => value.handlerInstance?.elim (toJson (reprStr value)) errorView

private def identity : ClassIdentity → Json
  | .object => toJson "object"
  | .type => toJson "type"
  | .int => toJson "int"
  | .list => toJson "list"
  | .str => toJson "str"
  | .linked id => toJson id.address

private def hierarchyView (hierarchy : ClassHierarchy) : Json :=
  Json.mkObj [("bases", toJson (hierarchy.bases.map identity)),
    ("best", identity hierarchy.bestBase), ("tail", toJson (hierarchy.mro.map identity))]

private def prepareView (table : Core.Closure.Executor.CodeTable) (cls : Core.Closure.LinkedClass) : Json := Id.run do
  let some ("__prepare__", fn) := cls.method | return Json.null
  let some row := table fn.code.key | return toJson "missing code row"
  if row.layout != fn.code.layout then return toJson "wrong layout"
  let body := match row.definition.body with
    | .assert (.eqText (.slot _) value) _ => "assert_text:" ++ text value
    | .ret (.readGlobal name) => "read_global:" ++ name
    | _ => "other"
  return Json.mkObj [("code", toJson fn.code.key), ("formals", toJson row.definition.parameters.slots.length),
    ("keywords", toJson cls.prepareKeywords), ("captures", toJson fn.captures.size), ("body", toJson body)]

private def retainedView (table : Core.Closure.Executor.CodeTable) (owner : Core.Closure.CellId)
    (binding : Core.Closure.HookBinding) : Json := Id.run do
  let (storedOwner, shape, fn) := match binding with
    | .prepare fn | .initialize fn => (owner, "function", fn)
    | .staticNew wrapper => (wrapper.owner, "staticmethod", wrapper.wrapped)
  let some row := table fn.function.code.key | return toJson "missing hook code"
  if row.layout != fn.function.code.layout || storedOwner != owner then return toJson "wrong hook owner or layout"
  return Json.mkObj [("name", toJson binding.kind.name), ("owner", toJson storedOwner.address),
    ("binding", toJson shape), ("code", toJson fn.function.code.key),
    ("formals", toJson row.definition.parameters.slots.length),
    ("keywords", toJson fn.keywordCollector), ("captures", toJson fn.function.captures.size)]

private def snapshot (table : Core.Closure.Executor.CodeTable) (heap : Heap) (lookup : String → Option Value)
    (names : List String) (error : Json) : Json :=
  let binding : Option Value → Json
    | some (.int n) => toJson n
    | some (.linkedClass cls) => Json.mkObj [("id", toJson cls.identity.address), ("name", toJson cls.name),
        ("module", toJson (text cls.moduleName)), ("base", toJson (cls.base.map fun c => c.address)),
        ("hierarchy", cls.hierarchy.elim Json.null hierarchyView),
        ("method", toJson (cls.method.map Prod.fst)),
        ("meta", identity (cls.metaclass.elim .type .linked)), ("prepare", prepareView table cls),
        ("hooks", toJson (cls.hooks.map (retainedView table cls.identity))),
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
        ("int", .builtin .int), ("list", .builtin .list), ("type", .stockTypeClass),
        ("TypeError", .exceptionClass .typeError)]⟩
      let stock := Seeded.linkedClassSeed base (Core.Text.ofString "__main__")
      let space := if mode == "no_builder" then
          { stock with builtins := base.builtins }
        else if mode == "no_name" then { stock with moduleGlobals := [] }
        else if mode == "no_type" then { stock with builtins := stock.builtins.filter (·.1 != "type") }
        else if mode == "type_alias" then stock.bindGlobal "type_alias" .stockTypeClass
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
            pure (snapshot compiled.table reached.heap reached.globals names error)
          | _ => throw (IO.userError "ordinary step budget")
        let reached := Seeded.run space compiled
        let error := match reached.completion with
          | .ok () => Json.null
          | .error (.raised (.runtime value)) => runtimeView value
          | .error (.raised value) => value.handlerInstance?.elim (toJson (reprStr value)) errorView
          | .error other => toJson (reprStr other)
        let seeded := snapshot compiled.table reached.heap (fun n => (reached.residual.lookupGlobal n).bind Seeded.ordinaryValue?) names error
        pure (Json.mkObj [("ordinary", ordinary), ("seeded", seeded)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", result)]).compress)

/- Enter the retained code at a frame boundary, not through M2, a descriptor,
   __build_class__, or a signature binder. `kwargs` is already a live dict. -/
private def comparePrepareBody (label : String) (source : Source.Module) (name : String) (bases : List Int)
    (keywords : List (String × Int)) : IO Unit := do
  let .ok compiled := compile source | throw (IO.userError "body: compile")
  let space := Seeded.linkedClassSeed ⟨[], [("type", .stockTypeClass)]⟩ (Core.Text.ofString "__main__")
  let (_, state) := Run.runPrefix compiled.table 4096 (.ready (Seeded.callbackSession space .empty) compiled.instructions)
  let .finished reached .normal := state | throw (IO.userError "body: class definition")
  let some (.linkedClass cls) := reached.globals "M2" | throw (IO.userError "body: M2 binding")
  let some ("__prepare__", fn) := cls.method | throw (IO.userError "body: retained method")
  let .ok row := Core.Closure.Dispatch.resolve compiled.table fn.code | throw (IO.userError "body: lookup row")
  let (kwargs, heap) := reached.heap.materializeDictionary (keywords.map fun (key, value) =>
    (.text (Core.Text.ofString key), .int value))
  let (bases, heap) := heap.materializeFreshTuple (bases.map .int)
  let inputs : List Value := [.text (Core.Text.ofString name), bases, .dictionary kwargs]
  let run (before : Heap) : IO (Heap × Core.Closure.Result) := do
    let .ok (heap, frame) := Core.Closure.Call.bindPositional row.parameters inputs (fn.freshFrame before)
      | throw (IO.userError "body: preselected formals")
    let (_, state) := Core.Closure.Executor.runPrefixWith compiled.table reached.globals .stock 4096
      (.running heap frame row.body [])
    let .finished after result := state | throw (IO.userError s!"body: no defined completion in {label}")
    pure (after, result)
  let (after, first) ← run heap
  let (last, second) ← run after
  let view (result : Core.Closure.Result) : Json × Json := match result with
    | .error error => (runtimeView error, Json.null)
    | .ok .none => (Json.null, Json.null)
    | .ok (.dictionary object) => (Json.null,
        (last.dictionaryEntries? object).elim (toJson "stale") (fun entries =>
          Json.mkObj (entries.map fun
            | (.text key, .int value) => (text key, toJson value)
            | _ => ("unsupported test entry", Json.null))))
    | .ok value => (Json.null, toJson (reprStr value))
  let marker (heap : Heap) := match heap.lookupGlobal reached.globals "marker" with
    | some (.int value) => toJson value
    | _ => Json.null
  let viewRun (before after : Heap) (value : Core.Closure.Result) :=
    let (error, result) := view value
    Json.mkObj [("error", error), ("result", result), ("allocated", toJson (after.next - before.next)),
      ("marker", marker after)]
  let fresh := match first, second with
    | .ok (.dictionary a), .ok (.dictionary b) => a != kwargs && b != kwargs && a != b
    | _, _ => false
  let result := Json.mkObj [("runs", toJson [viewRun heap after first, viewRun after last second]),
    ("fresh", toJson fresh)]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", result)]).compress)

/- Only a raw code-row test. `argument` is a supplied ordinary dictionary,
   not a class construction namespace. No staticmethod lookup or slot runs. -/
private def compareNewRow (label : String) (source : Source.Module) (receiver profile : String) : IO Unit := do
  let .ok compiled := compile source | throw (IO.userError "new row: compile")
  let space := Seeded.linkedClassSeed ⟨[], [("type", .stockTypeClass), ("stock_alias", .stockTypeClass),
    ("object", .stockObjectClass)]⟩ (Core.Text.ofString "__main__")
  let (_, state) := Run.runPrefix compiled.table 4096 (.ready (Seeded.callbackSession space .empty) compiled.instructions)
  let .finished reached .normal := state | throw (IO.userError "new row: class definition")
  let some (.linkedClass cls) := reached.globals "M2" | throw (IO.userError "new row: M2 binding")
  let some (.staticNew wrapper) := cls.hooks.find? (·.kind == .allocate) | throw (IO.userError "new row: wrapper")
  let some value := reached.globals receiver | throw (IO.userError s!"new row: receiver {receiver}")
  let fn := wrapper.wrapped.function
  let .ok row := Core.Closure.Dispatch.resolve compiled.table fn.code | throw (IO.userError "new row: lookup")
  let key (s : String) : Core.Module.Dictionary.Atom := .text (Core.Text.ofString s)
  let namespaceEntries := [(key "a", .int 1)] ++
    (if profile == "legacy" || profile == "no_module" then [] else [(key "__module__", .text (Core.Text.ofString "copied"))]) ++
    (if profile == "reserved" then [(key "__classcell__", .int 7)] else [])
  let (argument, heap) := reached.heap.materializeDictionary namespaceEntries
  let (kwargs, heap) := heap.materializeDictionary [(key "x", .int 5)]
  let name := if profile == "bad_name" then Value.int 7 else .text (Core.Text.ofString "C")
  let bases := if profile == "bad_bases" || profile == "bad_name" then Value.int 41 else .tuple []
  let namespaceArg := if profile == "bad_dict" then Value.int 7 else .dictionary argument
  let inputs := [value, name, bases, namespaceArg, .dictionary kwargs]
  let .ok (heap, frame) := Core.Closure.Call.bindPositional row.parameters inputs (fn.freshFrame heap)
    | throw (IO.userError "new row: formals")
  let (_, state) := Core.Closure.Executor.runPrefixWith compiled.table reached.globals .stock 4096
    (.running heap frame row.body [])
  let (after, error, cls) ← match state with
    | .finished h (.error error) => pure (h, runtimeView error, none)
    | .finished h (.ok .none) => pure (h, Json.null, none)
    | .finished h (.ok (.linkedClass created)) => pure (h, Json.null, some created)
    | .faulted h _ _ => pure (h, toJson "profile refusal", none)
    | _ => throw (IO.userError "new row: completion")
  let atomJson : Core.Module.Dictionary.Atom → Json
    | .int i => toJson i
    | .text s => toJson (text s)
    | _ => toJson "unexpected atom"
  let atomKey : Core.Module.Dictionary.Atom → String
    | .text s => text s
    | _ => "unexpected key"
  let fields := (after.dictionaryEntries? argument).elim Json.null fun entries =>
    Json.mkObj (entries.map fun (k, v) => (atomKey k, atomJson v))
  let classView ← match cls with
    | none => pure Json.null
    | some created => do
      let metaclassName ← match created.metaclass with
        | none => pure "type"
        | some id => do
          let .ok actual := Core.Closure.Class.actualMetaclassAt after created id |
            throw (IO.userError "new row: metaclass observation")
          let .linkedClass expected := value | throw (IO.userError "new row: linked metaclass expected")
          unless actual = expected do throw (IO.userError "new row: metaclass identity")
          pure actual.name
      let .ok update := Core.Closure.Executor.prepareItemStore after (.dictionary argument)
        (.text (Core.Text.ofString "a")) (.int 19) | throw (IO.userError "new row: mutate original")
      let .ok _ mutated := Core.Closure.Executor.applyHeapUpdateWith .ordinary after update |
        throw (IO.userError "new row: mutation commit")
      unless Core.Closure.Class.Heap.liveClass mutated created do throw (IO.userError "new row: copy lifetime")
      pure (Json.mkObj [("meta", toJson metaclassName), ("name", toJson created.name),
        ("module", toJson (text created.moduleName)), ("hierarchy", created.hierarchy.elim Json.null hierarchyView),
        ("fields_after_input_mutation", Json.mkObj (created.attributes.map fun (k,v) => (k, atomJson v)))])
  let result := Json.mkObj [("error", error), ("argument", fields), ("allocated", toJson (after.next - heap.next)),
    ("class", classView)]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", result)]).compress)
'''


def oracle(source, mode, extra_cells=0):
    namespace = dict(vars(builtins))
    env = {'__builtins__': namespace, '__name__': '__main__'}
    if mode == 'no_builder':
        del namespace['__build_class__']
    if mode == 'no_name':
        del namespace['__name__'], env['__name__']
    if mode == 'no_type':
        del namespace['type']
    if mode == 'type_alias':
        env['type_alias'] = type
    error = None
    try:
        exec(compile(source, '<fixture>', 'exec'), env)
    except Exception as exc:
        error = [type(exc).__name__, str(exc)]
    if mode == 'exec':
        return {'exec_normal': error is None}
    ids = {}
    if mode == 'lexical_cell':
        # A single checked class publishes after its real capture cell. Check
        # the oracle's function/cell first, then project the two allocations.
        cls, = [value for value in env.values() if type(value) is type]
        method, = [value for value in vars(cls).values() if inspect.isfunction(value)]
        assert method.__code__.co_freevars == ('__class__',)
        cell, = method.__closure__
        assert cell.cell_contents is cls
        extra_cells += 1
        ids[cls] = 1
    function_ids = {}
    roots = {object: 'object', type: 'type', int: 'int', list: 'list'}

    def identity(value):
        return roots[value] if value in roots else ids.setdefault(value, len(ids))

    def view(value):
        if not isinstance(value, type):
            return value if type(value) is int else None
        address = identity(value)
        vector = len(value.__bases__) > 1 or value.__bases__ == (type,) or type(value) is not type
        hook_names = {'__prepare__', '__new__', '__init__'}
        retained = []
        multi = value.__bases__ == (type,) and any(name in vars(value) for name in ('__new__', '__init__'))
        if multi:
            for name, stored in vars(value).items():
                if name not in hook_names:
                    continue
                if name == '__new__':
                    assert type(stored) is staticmethod and vars(value)[name] is stored
                    fn = stored.__func__
                    assert fn is not stored
                else:
                    fn = stored
                assert inspect.isfunction(fn) and getattr(value, name) is fn and fn.__globals__ is env
                parameters = inspect.signature(fn).parameters
                keywords = next((k for k, v in parameters.items() if v.kind is v.VAR_KEYWORD), None)
                retained.append(dict(name=name, owner=address, binding=type(stored).__name__,
                                     code=function_ids.setdefault(fn, len(function_ids)), formals=len(parameters),
                                     keywords=keywords, captures=len(fn.__code__.co_freevars)))
        prepare = None
        if not multi and '__prepare__' in vars(value):
            fn = vars(value)['__prepare__']
            assert inspect.isfunction(fn) and value.__prepare__ is fn and fn.__globals__ is env
            parameters = inspect.signature(fn).parameters
            keywords = next((k for k, v in parameters.items() if v.kind is v.VAR_KEYWORD), None)
            instructions = list(dis.get_instructions(fn))
            global_read = next((ins.argval for ins in instructions if ins.opname == 'LOAD_GLOBAL'), None)
            constant = next((ins.argval for ins in instructions if ins.opname == 'LOAD_CONST'
                             and isinstance(ins.argval, str)), None)
            body = f'read_global:{global_read}' if global_read else f'assert_text:{constant}' if constant else 'other'
            prepare = dict(code=function_ids.setdefault(fn, len(function_ids)), formals=len(parameters),
                           keywords=keywords, captures=len(fn.__code__.co_freevars), body=body)
        return {'id': address, 'name': value.__name__, 'module': value.__module__,
                'base': None if vector or value.__base__ is object else identity(value.__base__),
                'meta': identity(type(value)), 'prepare': prepare, 'hooks': retained,
                'hierarchy': {'bases': [identity(b) for b in value.__bases__], 'best': identity(value.__base__),
                              'tail': [identity(b) for b in value.__mro__[1:]]} if vector else None,
                'method': None if multi else next((k for k, v in vars(value).items() if type(v) is type(oracle)), None),
                'fields': {k: v for k, v in vars(value).items()
                           if not k.startswith('__') and type(v) is not type(oracle)}}
    bindings = {name: view(env.get(name)) for name in NAMES}
    return dict(bindings=bindings, cells=len(ids) + extra_cells, error=error)


def oracle_body(source, name, bases, keywords):
    env = {'__name__': '__main__'}
    exec(compile(source, '<prepare>', 'exec'), env)
    # CPython binds normally here. Compare only the body after binding,
    # including the reached return, exception and global writes.
    hook = vars(env['M2'])['__prepare__']
    views, results = [], []
    for _ in range(2):
        error, result = None, None
        try:
            result = hook(name, tuple(bases), **keywords)
        except Exception as exc:
            error = [type(exc).__name__, exc.args[0] if isinstance(exc, KeyError) else str(exc)]
        views.append(dict(error=error, result=result, marker=env.get('marker'), allocated=int(type(result) is dict)))
        results.append(result)
    return dict(runs=views, fresh=all(type(obj) is dict for obj in results) and results[0] is not results[1])


def oracle_new_row(source, receiver, profile):
    env = {'__name__': '__main__', 'stock_alias': type, 'object': object, 'type': type}
    exec(compile(source, '<new row>', 'exec'), env)
    wrapper = vars(env['M2'])['__new__']
    assert type(wrapper) is staticmethod
    argument = {'a': 1}
    if profile not in ('legacy', 'no_module'):
        argument['__module__'] = 'copied'
    if profile == 'reserved':
        argument['__classcell__'] = 7
    name = 7 if profile == 'bad_name' else 'C'
    bases = 41 if profile in ('bad_bases', 'bad_name') else ()
    error, cls = None, None
    try:
        cls = wrapper.__func__(env[receiver], name, bases, 7 if profile == 'bad_dict' else argument, x=5)
    except Exception as exc:
        error = [type(exc).__name__, str(exc)]
    before_mutation = argument.copy()
    argument['a'] = 19
    class_view = None
    if cls is not None:
        assert type(cls) is env[receiver]
        assert cls.__bases__ == (object,) and cls.__base__ is object and cls.__mro__ == (cls, object)
        class_view = dict(meta=type(cls).__name__, name=cls.__name__, module=cls.__module__,
                          hierarchy=dict(bases=['object'], best='object', tail=['object']),
                          fields_after_input_mutation={k:v for k,v in vars(cls).items() if not k.startswith('__')})
    if profile in ('reserved', 'no_module', 'rebound'):
        if profile == 'no_module':
            assert error is None and class_view['module'] == '__main__'
        elif profile == 'reserved':
            assert error == ['TypeError', "__classcell__ must be a nonlocal cell, not <class 'int'>"]
        else:
            assert error and error[0] == 'TypeError'
        error, cls, class_view = 'profile refusal', None, None
    return {'error':error, 'argument':before_mutation, 'allocated':int(cls is not None), 'class':class_view}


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
    type_prefix = pins['testclasses2'].splitlines(keepends=True)[0]
    assert hashlib.sha256(type_prefix.encode('ascii')).hexdigest() == (
        '99a29db4d24c7c9536acf8a1443204c2d03d4f1a191a1860aafbdf1a4a687883')
    hook_prefixes = {n: ''.join(pins['testclasses3'].splitlines(keepends=True)[:n]) for n in (3, 4, 7, 10, 15, 16, 24)}
    for n, digest in {
        3: '31b3c0cebda759899a323e0411f69372fee0ff73756ae33e34d4a5fecd773e7f',
        4: '6ccfdf775b7f0b5d496f0a76723785ea69b4d6bcc16f64cfa7a613c190953118',
        7: '6975e4de70198e2edd609bd69e79545f3402b012e4fe06275c4fd7efde748f45',
        10: 'fa8c17a778c50be1e372ef7075884eaadd6f47c093f2303b3194dbbc1619c281',
        15: '8d25b70dff91185f9825aad9cbc194122e3bda28604ca6bbc03ba4775f81af2e',
        16: 'a7e3fcb3e675b8e66de21721471d0a6c45fa2729ec59e5aa4424912bdd1e51c1',
        24: '0affa341dfdff17bb67a2da3e57a20014b7fbb44f37cf58e0c30f010659b3f8f',
    }.items():
        assert hashlib.sha256(hook_prefixes[n].encode('ascii')).hexdigest() == digest
    prepare = '''class M2(type):
 def __prepare__(name, bases): return marker
'''
    stop = '# unsupported hook use\n'
    multi = '''class M2(type):
 marker = 3
 def __init__(self, name, bases, space, **kw): return missing
 before = marker
 def __prepare__(name, bases): return {}
 marker = 4
 def __new__(cls, name, bases, space, **kw): pass
 after = marker
'''
    paired = 'class A: pass\nclass B(int, A): pass\n'
    cases = {
        'testbools8': ('stock', pins['testbools8']),
        'testclasses4': ('exec', pins['testclasses4']),
        'testclasses1_A_prefix': ('stock', pins['testclasses1'].split('class B(', 1)[0]),
        'testclasses1_B_prefix': ('stock', pins['testclasses1'].split('class C(', 1)[0]),
        'testclasses1_full': ('stock', pins['testclasses1']),
        'starred_list_display_excluded': ('reject:A', 'class A(*[object]): pass\n'),
        **{f'testclasses3_line{n}': ('stock', hook_prefixes[n]) for n in (3, 4, 7, 10, 15, 16, 24)},
        'hooks_order_and_owner': ('stock', multi + '''HookAlias = M2
class HookB(type):
 def __new__(cls, name, bases, space): pass
assert HookAlias is M2
assert M2.before == 3
assert M2.after == 4
'''),
        'hooks_live_base': ('type_alias', 'type = 7\n' + multi.replace('(type)', '(type_alias)')),
        'hooks_body_late_failure': ('stock', 'M2 = 13\n' + multi + ' after = absent\n'),
        'hooks_body_between_failure': ('stock', 'M2 = 13\n' + multi.replace('before = marker', 'before = absent')),
        'hooks_header_before_body': ('no_type', 'M2 = 13\n' + multi.replace('before = marker', 'before = absent')),
        'hooks_refuse_selection': ('hookcutoff', multi + 'C = 13\n' + stop + 'class C(metaclass=M2): pass\n'),
        'hooks_refuse_call': ('hookcutoff', multi + 'C = 13\n' + stop + 'C = M2()\n'),
        'hooks_duplicate_rejected': ('reject:M2', multi + ' def __new__(cls, name, bases, space): pass\n'),
        'hooks_explicit_decorator_rejected': ('reject:M2', multi.replace(' def __new__', ' @staticmethod\n def __new__')),
        'prepare_starred_assertion_rejected': ('reject:M2', prepare.replace('return marker', 'assert bases == (*xs,)')),
        'prepare_mapping_unpack_rejected': ('reject:M2', prepare.replace('return marker', 'return {**marker}')),
        'prepare_computed_return_rejected': ('reject:M2', prepare.replace('return marker', 'return {"a": name}')),
        'prepare_live_link': ('stock', '''marker = 3
class M2(type):
 marker = 4
 def __prepare__(name, bases): return marker
 before = marker
HookAlias = M2
class HookB(type):
 def __prepare__(name, bases): return marker
marker = 7
assert HookAlias is M2
assert M2.__mro__ == (M2, type, object)
'''),
        'prepare_header_failure': ('no_type', 'M2 = 13\n' + prepare.replace(' def', ' x = body_missing\n def')),
        'prepare_implicit_name_failure': ('no_name', 'M2 = 13\n' + prepare.replace(' def', ' x = body_missing\n def')),
        'prepare_body_before': ('stock', 'M2 = 13\n' + prepare.replace(' def', ' x = body_missing\n def')),
        'prepare_body_after': ('stock', 'M2 = 13\n' + prepare + ' x = body_missing\n'),
        'prepare_live_base_alias': ('type_alias', 'type = 7\n' + prepare.replace('(type)', '(type_alias)')),
        'prepare_hook_refused': ('hookcutoff', hook_prefixes[3] + 'C = 13\n' + stop +
                                 'class C(metaclass=M2): x = body_missing\n'),
        'prepare_call_refused': ('hookcutoff', hook_prefixes[3] + 'C = 13\n' + stop + 'C = M2()\n'),
        'prepare_deeper_type_refused': ('hookcutoff', hook_prefixes[3] + 'C = 13\n' + stop + 'class C(M2): pass\n'),
        'prepare_defaults_rejected': ('reject:M2', prepare.replace('name, bases', 'name, bases=()')),
        'prepare_decorator_rejected': ('reject:M2', prepare.replace(' def', ' @staticmethod\n def')),
        'new_slot_wrong_signature_rejected': ('reject:M2', prepare.replace('__prepare__', '__new__')),
        'testclasses2': ('stock', pins['testclasses2']),
        'testclasses2_metaclass_prefix': ('stock', type_prefix),
        'type_metadata': ('stock', '''class M(type): pass
assert M.__class__ is type
assert M.__base__ is type
assert M.__bases__ == (type,)
assert M.__mro__ == (M, type, object)
class A(metaclass=M): x = 5
assert A.__class__ is M
assert A.__base__ is object
assert A.x == 5
class B(A): pass
assert B.__class__ is M
assert B.__base__ is A
assert B.__mro__ == (B, A, object)
class C(B, metaclass=M): pass
assert C.__class__ is M
assert C.__mro__ == (C, B, A, object)
'''),
        'type_alias': ('type_alias', '''type = 7
class M(type_alias): pass
assert M.__class__ is type_alias
assert M.__bases__ == (type_alias,)
'''),
        'type_not_replaced_with_object': ('stock', '''class M(type): pass
class N(type): pass
class A(metaclass=M): pass
assert A.__class__ is N
'''),
        'type_missing': ('no_type', 'C = 13\nclass C(type): pass\n'),
        'type_shadow': ('stock', 'type = 7\nC = 13\nclass C(type): pass\n'),
        'type_shadow_runs_body_first': ('stock', 'type = 7\nC = 13\nclass C(type): x = body_missing\n'),
        'type_module_name': ('no_name', 'C = 13\nclass C(type): pass\n'),
        'type_builder_first': ('no_builder', 'class C(base_missing, metaclass=meta_missing): pass\n'),
        'type_base_before_keyword': ('stock', 'class C(base_missing, metaclass=meta_missing): pass\n'),
        'type_keyword_before_body': ('stock', '''class M(type): pass
class A(metaclass=M): pass
C = 13
class C(A, metaclass=meta_missing): x = body_missing
'''),
        'type_conflict_before_body': ('stock', '''class M(type): pass
class N(type): pass
class A(metaclass=M): pass
C = 13
class C(A, metaclass=N): x = body_missing
'''),
        'type_body_before_publication': ('stock', '''class M(type): pass
class A(metaclass=M): pass
C = 13
class C(A, metaclass=type): x = body_missing
'''),
        'type_custom_namespace': ('cutoff:M', 'class M(type): marker = 1\n'),
        'type_hierarchy_outside_profile': ('cutoff:N', 'class M(type): pass\nclass N(M): pass\n'),
        'testclasses9': ('stock', pins['testclasses9']),
        'init_exact_error': ('stock', pins['testclasses9'].split('try:', 1)[0] + 'after = 13\nafter = A()\n'),
        'method_late_global': ('stock', '''x = 17
class A(object):
  x = 4
  def __init__(self): assert x == 29
  y = x
x = 29
A()
after = 7
'''),
        'method_no_class_fallback': ('stock', '''class A:
  x = 4
  def __init__(self): assert x == 4
after = 13
after = A()
'''),
        'initializer_effect_before_error': ('stock', '''before = 2
after = 13
class A:
  def __init__(self):
    global before
    before = 7
    return 5
after = A()
'''),
        'separate_method_code_keys': ('stock', '''class A:
  def __init__(self):
    global before
    before = 7
class B:
  def __init__(self):
    global after
    after = 9
A()
B()
'''),
        'method_overwritten': ('stock', '''class A:
  def f(self): return 5
  f = 13
assert A.f == 13
'''),
        'method_class_failure_no_publish': ('stock', '''A = 13
class A:
  def f(self): return 7
  y = missing
'''),
        'method_defaults_cutoff': ('reject:A', '''x = 17
class A:
  x = 4
  def f(self, a=x, b=5): return a
  x = 9
'''),
        'method_lexical_class_cell': ('lexical_cell', 'class A:\n  def f(self): return __class__\n'),
        'method_super_cell_cutoff': ('reject:A', 'class A:\n  def f(self): return super()\n'),
        'method_nested_closure_cutoff': ('reject:A', '''class A:
  def f(self):
    x = 4
    def inner(): return x
    return inner
'''),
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
        'starred_reached_alias': ('stock', paired + '''alias = B
before = 7
class B(alias, *(int,), A):
  x = before
assert B.__bases__ == (alias, int, A)
assert B.__mro__ == (B, alias, int, A, object)
assert B.x == 7
'''),
        'starred_reached_empty_tuple': ('stock', paired + '''spread = ()
class C(B, *spread, int): pass
assert C.__bases__ == (B, int)
assert C.__mro__ == (C, B, int, A, object)
'''),
        'starred_expansion_before_later_read': ('stock', paired +
            'C = 13\nclass C(B, *1, later_missing): pass\nafter = 7\n'),
        'starred_items_before_validation': ('stock', paired +
            'C = 13\nclass C(B, *(1, inner_missing), later_missing): pass\nafter = 7\n'),
        'starred_later_read_before_validation': ('stock', paired +
            'C = 13\nclass C(B, *(1,), later_missing): pass\nafter = 7\n'),
        'starred_metaclass_before_body': ('stock', paired +
            'C = 13\nclass C(B, *(int, 1)):\n  x = body_missing\nafter = 7\n'),
        'starred_layout': ('stock', paired + 'C = 13\nclass C(B, *(list, A)): pass\nafter = 7\n'),
        'starred_body_before_layout': ('stock', paired +
            'C = 13\nclass C(B, *(list, A)):\n  x = body_missing\nafter = 7\n'),
        'starred_duplicate_alias': ('stock', paired +
            'alias = B\nC = 13\nclass C(B, *(int, alias)): pass\nafter = 7\n'),
        'starred_layout_before_duplicate': ('stock', paired +
            'C = 13\nclass C(B, *(list, B)): pass\nafter = 7\n'),
        'starred_c3': ('stock', paired + 'C = 13\nclass C(A, *(B, int)): pass\nafter = 7\n'),
        'starred_body_before_c3': ('stock', paired +
            'C = 13\nclass C(A, *(B, int)):\n  x = body_missing\nafter = 7\n'),
        'starred_list_layout_reuse': ('stock', '''class A: pass
class B(list, A): pass
class C(B, *(list, A)): pass
assert C.__bases__ == (B, list, A)
assert C.__mro__ == (C, B, list, A, object)
'''),
        'starred_two_parent_mros_conflict': ('stock', '''class A: pass
class B: pass
class C(A, B): pass
class D(B, A): pass
class C(C, *(D,)): pass
after = 7
'''),
    }
    effect_body = '''marker = 0
left = 1
class M2(type):
 def __prepare__(name, bases, **kwargs):
  global marker
  marker = 1
  assert bases == (left, right)
  marker = 2
  return {"a": 1}
'''
    bodies = {
        'body_line4': (hook_prefixes[4], 'C', [], {}),
        'body_line4_false': (hook_prefixes[4], 'C', [1], {}),
        'body_line7_fresh': (hook_prefixes[7], 'C', [], {'x': 5}),
        'body_name_before_tuple': (hook_prefixes[7], 'no', [1], {}),
        'body_tuple_before_key': (hook_prefixes[7], 'C', [1], {}),
        'body_missing_key': (hook_prefixes[7], 'C', [], {}),
        'body_false_item': (hook_prefixes[7], 'C', [], {'x': 6}),
        'body_present_metaclass': (hook_prefixes[7], 'C', [], {'x': 5, 'metaclass': 1}),
        'body_tuple_display_reads_before_compare': (effect_body, 'C', [99], {}),
        'body_effect_then_false': (effect_body + 'right = 2\n', 'C', [99, 2], {}),
        'body_effect_then_fresh_return': (effect_body + 'right = 2\n', 'C', [1, 2], {}),
    }
    direct = '''class M2(type):
 def __new__(cls, name, bases, space, **kw):
  space["b"] = 2
  return stock_alias.__new__(cls, name, bases, space)
 def __init__(self, name, bases, space): assert False
'''
    new_rows = {
        'new_row_match': (hook_prefixes[15], 'M2', 'legacy'),
        'new_row_alias': (hook_prefixes[15] + 'HookAlias = M2\n', 'HookAlias', 'legacy'),
        'new_row_other_class': (hook_prefixes[15] + 'class HookB(type): pass\n', 'HookB', 'legacy'),
        'new_row_write_then_failure': (hook_prefixes[15] + '    assert False\n', 'M2', 'legacy'),
        'explicit_new_exact_row': (hook_prefixes[16], 'M2', 'scalar'),
        'explicit_new_no_implicit_init': (hook_prefixes[24], 'M2', 'scalar'),
        'explicit_new_alias': (direct + 'HookAlias = M2\n', 'HookAlias', 'scalar'),
        'explicit_new_stock_meta': (direct, 'type', 'scalar'),
        'explicit_new_exact_non_type': (direct + 'HookAlias = 7\n', 'HookAlias', 'bad_name'),
        'explicit_new_not_subtype': (direct, 'object', 'bad_name'),
        'explicit_new_name_then_bases': (direct, 'M2', 'bad_name'),
        'explicit_new_bad_bases': (direct, 'M2', 'bad_bases'),
        'explicit_new_bad_dict': (direct.replace('  space["b"] = 2\n', ''), 'M2', 'bad_dict'),
        'explicit_new_missing_receiver_first': (direct.replace('stock_alias.__new__(cls, name', 'missing_receiver.__new__(missing_cls, name'), 'M2', 'scalar'),
        'explicit_new_missing_arg_before_subtype': (direct.replace('bases, space)\n', 'bases, missing_space)\n', 1), 'object', 'scalar'),
        'explicit_new_first_missing_arg': (direct.replace('__new__(cls, name, bases, space)\n', '__new__(first, second, bases, space)\n'), 'M2', 'scalar'),
        'explicit_new_missing_module_refusal': (direct, 'M2', 'no_module'),
        'explicit_new_reserved_namespace_refusal': (direct, 'M2', 'reserved'),
        'explicit_new_rebound_receiver_refusal': (direct.replace('stock_alias.__new__', 'type.__new__') + 'type = object\n', 'M2', 'rebound'),
    }
    snippets, expected = [], {}
    for i, (label, (mode, source)) in enumerate(cases.items()):
        if not mode.startswith('reject:'):
            # A reached instance uses two modeled cells (instance and dictionary).
            extra_cells = 2 * int(label in {'testclasses9', 'init_exact_error', 'method_late_global',
                                            'method_no_class_fallback', 'initializer_effect_before_error'})
            if label == 'separate_method_code_keys':
                extra_cells = 4
            if mode == 'hookcutoff':
                expected[label] = {'prefix': oracle(source.split(stop)[0], 'stock'), 'stock': oracle(source, 'stock')}
            else:
                expected[label] = oracle(source, mode, extra_cells)
        else:
            # The full pins and the audited prefixes succeed on stock CPython.
            env = {'__name__': '__main__'}
            exec(compile(source, label, 'exec'), env)
            expected[label] = {'normal': True}
        _, marker, tail = emitter['emit'](ast.parse(source, feature_version=(3, 7)), source).partition('public def pythonSource')
        assert marker
        names = emitter['lean_list'](map(quote, NAMES))
        snippets.append(f'section\nopen Source\nprivate def program_{i}' + tail.replace(' : Module ', ' : Source.Module ', 1)
                        + f'#eval compareClass {quote(label)} {quote(mode)} program_{i} {names}\nend\n')
    for i, (label, (source, name, bases, keywords)) in enumerate(bodies.items()):
        expected[label] = oracle_body(source, name, bases, keywords)
        _, marker, tail = emitter['emit'](ast.parse(source, feature_version=(3, 7)), source).partition('public def pythonSource')
        assert marker
        bindings = emitter['lean_list'](f'({quote(key)}, {value})' for key, value in keywords.items())
        operands = emitter['lean_list'](str(n) for n in bases)
        snippets.append(f'section\nopen Source\nprivate def body_{i}' + tail.replace(' : Module ', ' : Source.Module ', 1)
                        + f'#eval comparePrepareBody {quote(label)} body_{i} {quote(name)} {operands} {bindings}\nend\n')
    for i, (label, (source, receiver, profile)) in enumerate(new_rows.items()):
        expected[label] = oracle_new_row(source, receiver, profile)
        _, marker, tail = emitter['emit'](ast.parse(source, feature_version=(3, 7)), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def new_body_{i}' + tail.replace(' : Module ', ' : Source.Module ', 1)
                        + f'#eval compareNewRow {quote(label)} new_body_{i} {quote(receiver)} {quote(profile)}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + LEAN, snippets)
    args.output.write_text(json.dumps(dict(cpython=expected, lean=rows, pins=PINS), indent=2, sort_keys=True) + '\n')
    assert rows.keys() == cases.keys() | bodies.keys() | new_rows.keys()
    for label, observed in rows.items():
        if label in bodies or label in new_rows:
            assert observed == expected[label], (label, observed, expected[label])
        elif cases[label][0].startswith('reject:'):
            name = cases[label][0].split(':')[1]
            assert f'.moduleClassProfile "{name}"' in observed.get('rejected', ''), (label, observed)
        elif cases[label][0].startswith('cutoff:'):
            name = cases[label][0].split(':')[1]
            assert expected[label]['bindings'][name]['name'] == name and expected[label]['error'] is None
            bindings = dict(expected[label]['bindings'], **{name: None})
            cells = expected[label]['cells'] - 1
            for runner in ('ordinary', 'seeded'):
                residual = observed[runner]
                assert residual['bindings'] == bindings and residual['cells'] == cells, residual
                assert isinstance(residual['error'], str) and 'unsupported' in residual['error'], residual
        elif cases[label][0] == 'hookcutoff':
            for runner in ('ordinary', 'seeded'):
                residual = dict(observed[runner])
                error = residual.pop('error')
                assert isinstance(error, str) and 'unsupported' in error, (label, error)
                assert residual == {k: v for k, v in expected[label]['prefix'].items() if k != 'error'}, (label, residual)
        elif cases[label][0] == 'exec':
            assert observed == expected[label] == {'exec_normal': True}, observed
        else:
            assert observed == {runner: expected[label] for runner in ('ordinary', 'seeded')}, (label, observed, expected[label])
    count = sum(mode in ('stock', 'no_name', 'no_builder', 'no_type', 'type_alias', 'lexical_cell')
                for mode, _ in cases.values())
    cutoffs = sum(mode.startswith(('reject:', 'cutoff:', 'hookcutoff')) for mode, _ in cases.values())
    print(f'passed: {2 * count} Ordinary/Seeded observations, unchanged bounded exec, and {cutoffs} cutoffs')
    print(f'passed: {2 * len(bodies)} prepare and {len(new_rows)} raw new body runs with already-bound ordinary frames')


if __name__ == '__main__':
    main()
