#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare captured class hook entry and first fault with CPython 3.13.5."""

import argparse
import ast
import builtins
from hashlib import sha256
import json
from pathlib import Path
import re
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
REPLAY = runpy.run_path(str(ROOT/'scripts/replay-python-legacy.py'))
EMIT = runpy.run_path(str(ROOT/'tools/python-source/source_ast.py'))['emit']
HELPERS = runpy.run_path(str(ROOT/'scripts/check-python-dictionary-callback.py'))['helpers']
PIN = 'original/k-python/programs/testclasses3.py'
DIGEST = 'ad6cf9a0bbd4ac7a071acfc93435a72932bcde28a33bbc0ed4f5aca0920fb04b'
HOOKS = ('__prepare__', '__new__', '__init__')
PROFILES = tuple(f'stock{h}_{p}' for h in ('', '_helpers') for p in ('builtin', 'preamble'))

LEAN = REPLAY['PREAMBLE'].replace('set_option maxRecDepth',
    'meta import Silmaril.Languages.Python.Core.Closure.Executor.ClassStatement.Defs\n\nset_option maxRecDepth', 1)
LEAN += REPLAY['SUPPLEMENTAL'].split('private def result', 1)[0] + r'''
open Core.Closure (Heap)
open Core.Closure.Executor
private def key (name : String) : Core.Module.Dictionary.Atom := .text (Core.Text.ofString name)

private def classHooks (space : Namespace) : List (Nat × String) :=
  match space.lookupGlobal "M2" with
  | some (.linkedClass cls) => cls.hooks.map fun h =>
    let fn := match h with
      | .prepare f | .initialize f => f.function
      | .staticNew wrapper => wrapper.wrapped.function
    (fn.code.key, h.kind.name)
  | _ => []

private def observation {source : Source.Module} (code : Compiled source) (space : Namespace)
    (captures : Bool) : Json :=
  let (heap, builtins) := if captures then
    let (id, heap) := Heap.empty.allocate (Core.Closure.namespaceDictionaryData
      [(key "__name__", .atom (.text (Core.Text.ofString "builtins"))), (key "__build_class__", .buildClass)])
    (heap, some ⟨id.address⟩)
    else (Heap.empty, none)
  let ctx : Seeded.CallContext := { heap, table := code.table, fuel := 1000, frameBuiltins := builtins }
  let whole := Seeded.runInstructionsIn space ctx code.instructions
  let before := code.instructions.takeWhile fun | .preparedClass _ => false | _ => true
  let detail := match code.instructions[before.length]? with
    | some (.preparedClass plan) =>
      let prior := Seeded.runInstructionsIn space ctx before
      match prior.completion with
      | .error _ => Json.null
      | .ok () =>
        let step := { ctx with heap := prior.heap }
        let (events, result) := Seeded.runPreparedClass prior.residual step plan
        let known := classHooks prior.residual
        let entries := events.filterMap fun
          | .enter (.function fn) => some ((known.lookup fn.code.key).getD "unknown")
          | _ => none
        let prepared : Option Core.Module.Dictionary.Object := events.findSome? fun
          | .resume (.ok (.dictionary obj)) => some obj
          | _ => none
        let reached := match result with | .ok _ h | .error _ h => h
        let items := (prepared.bind reached.namespaceDictionaryEntries?).getD []
        let fields := ["a", "b"].filterMap fun name =>
          match Core.Module.Dictionary.namespaceLookup items (key name) with
          | some (.atom (.int i)) => some (name, i)
          | _ => none
        let stop := match result with | .ok _ _ => Json.null | .error error _ => toJson (reprStr error)
        Json.mkObj [("entries", toJson entries), ("stop", stop), ("namespace", toJson fields)]
    | _ => Json.null
  let published := (whole.residual.lookupGlobal "C").map fun
    | .linkedClass cls => Json.mkObj [("class", toJson cls.name), ("meta", toJson cls.metaclass.isSome)]
    | .int i => toJson i
    | _ => Json.null
  Json.mkObj [("completion", toJson (reprStr whole.completion)), ("C", toJson published), ("detail", detail)]

private def probe (tag : String) (source : Source.Module) (aliasName : String) : IO Unit := do
  let row := match compile source with
    | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
    | .ok compiled => Json.mkObj ([false, true].flatMap fun helpers => [false, true].map fun preamble =>
      let placement : Seeded.SeedPlacement := if preamble then .preamble else .builtin
      let profile := "stock" ++ (if helpers then "_helpers" else "") ++ (if preamble then "_preamble" else "_builtin")
      let base := if helpers then withHelpers placement else stock placement
      let space := if aliasName.isEmpty then base else base.bindGlobal aliasName .stockTypeClass
      (profile, Json.mkObj [("captured", observation compiled space true), ("projected", observation compiled space false)]))
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", row)]).compress)
'''


def recipes(corpus):
    legacy = HELPERS(corpus)
    extras = HELPERS(corpus, names=('___assertTrue', '___assertFalse', '___assertIs', '___assertIsNot',
                                   '___assertIn', '___assertNotIn', '___assertFail'))
    names = re.findall(r'\("(\w+)", \.(?:builtin|exceptionClass|stockObjectClass|stockTypeClass)\b', REPLAY['SUPPLEMENTAL'])
    stock = {name: getattr(builtins, name) for name in names}
    stock.update(slice=slice, AssertionError=AssertionError, __build_class__=__build_class__, __name__='builtins')
    return {mask: dict(dict(legacy, **(extras if '_helpers' in mask else {})), __name__='__main__', __builtins__=stock)
            if mask.endswith('_preamble') else
            dict(__name__='__main__', __builtins__=dict(stock, **dict(legacy, **(extras if '_helpers' in mask else {}))))
            for mask in PROFILES}


def observe(code, recipe, captured, alias):
    module = dict(recipe['__builtins__'])
    frame_builtins = {'__name__':'builtins', '__build_class__':__build_class__} if captured else module
    env = dict(recipe, __builtins__=module)
    if alias:
        env[alias] = type
    entries, deliveries, prepared = [], [], []
    fault = None

    def trace(frame, event, payload):
        if frame.f_code is code and event == 'call':
            assert frame.f_builtins is module
            env['__builtins__'] = frame_builtins
        if frame.f_code is code and event == 'exception':
            deliveries.append(frame.f_lineno)
        if frame.f_code.co_filename != code.co_filename or frame.f_code.co_name not in HOOKS:
            return trace
        name = frame.f_code.co_name
        if event == 'call':
            entries.append(name)
            assert frame.f_builtins is frame_builtins
            if name != '__prepare__':
                assert frame.f_locals['classdict'] is prepared[0]
            if name == '__new__':
                assert frame.f_locals['cls'] is env['M2']
        if event == 'return' and name == '__prepare__' and isinstance(payload, dict):
            prepared.append(payload)
        return trace

    previous = sys.gettrace()
    try:
        sys.settrace(trace)
        exec(code, env)
    except Exception as exc:
        fault = dict(type=type(exc).__name__, name=getattr(exc, 'name', None))
    finally:
        sys.settrace(previous)
    C = env.get('C')
    if isinstance(C, type):
        C = dict(class_=C.__name__, meta=type(C) is env['M2'])
        C['class'] = C.pop('class_')
    return dict(entries=entries, fault=fault, C=C, deliveries=deliveries,
                namespace=[[k, v] for k, v in (prepared[0].items() if prepared else ()) if k in ('a','b')])


def verify(label, row, cp):
    assert row['C'] == cp['C'], (label, row, cp)
    if cp['fault'] is None:
        assert row['completion'] == 'Except.ok ()', (label, row)
    else:
        assert cp['fault']['type'] == 'NameError', (label, cp)
        assert f'nameError "{cp["fault"]["name"]}"' in row['completion'], (label, row, cp)
    if cp['entries']:
        detail = row['detail']
        assert detail['entries'] == cp['entries'] and detail['namespace'] == cp['namespace'], (label, row, cp)
        if cp['fault']:
            phase = ('prepare', 'allocate', 'initialize')[len(cp['entries'])-1]
            assert f'Phase.{phase}' in detail['stop'], (label, detail)
        else:
            assert detail['stop'] is None, (label, detail)


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--corpus', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--observe-parent', action='store_true')
    args = parser.parse_args()
    raw = (args.corpus/'tests/python/programs'/PIN).read_bytes()
    assert sha256(raw).hexdigest() == DIGEST
    sources, hashes, incomplete = {}, {}, []
    lines = raw.splitlines(keepends=True)
    for n in range(1,len(lines)+1):
        tag, prefix = f'pin:{n}', b''.join(lines[:n])
        hashes[tag] = sha256(prefix).hexdigest()
        try:
            compile(prefix, tag, 'exec', dont_inherit=True)
        except IndentationError:
            incomplete.append(tag)
        else:
            sources[tag] = (prefix.decode(), '')
    text = raw.decode()
    sources.update({
        'global-wins': (text, 'type'),
        'prior-C': (text.replace('class C(metaclass=', 'C = 7\nclass C(metaclass='), ''),
        'prepare-miss': (text.replace('    assert name == "C"', '    seen = type\n    assert name == "C"', 1), ''),
        'init-miss': (text.replace('return type.__new__', 'return real_type.__new__').replace(
            '    self.c = 3', '    seen = type\n    self.c = 3'), 'real_type'),
    })
    snippets, expected = [], {}
    supplies = recipes(args.corpus)
    for index,(label,(source,alias)) in enumerate(sources.items()):
        code = compile(source,label,'exec',dont_inherit=True)
        expected[label] = {mask:{lane:observe(code,recipe,capture,alias)
                            for lane,capture in [('captured',True),('projected',False)]} for mask,recipe in supplies.items()}
        emitted = EMIT(ast.parse(source),source)
        _, marker, body = emitted.partition('public def pythonSource')
        assert marker, label
        name = f'source{index}'
        snippets.append(f'section\nopen Source\nprivate def {name}'+body.replace(' : Module ', ' : Source.Module ', 1)+
                        f'\n#eval probe "{label}" {name} "{alias}"\nend\n')
    preamble = LEAN
    if args.observe_parent:
        preamble = preamble.replace('Seeded.runPreparedClass prior.residual step plan',
            '''ClassStatement.run step.table (Seeded.callbackSession prior.residual step.heap).globals
              (Seeded.classStatementBuilder prior.residual step) plan ClassStatement.hookFuel step.heap''')
    rows = {}
    for i in range(0,len(snippets),12):
        rows.update(REPLAY['run_batch'](ROOT,preamble,snippets[i:i+12]))
    args.output.write_text(json.dumps(dict(rows=rows,cpython=expected,prefixes=hashes,incomplete=incomplete),indent=2)+'\n')
    if not args.observe_parent:
        for label,row in rows.items():
            if 'compiler' in row:
                assert label.startswith('pin:') and int(label[4:]) < 26, (label,row)
                continue
            for profile,lanes in row.items():
                for lane,data in lanes.items():
                    # Earlier physical prefixes select different class-definition
                    # profiles and never enter a prepared statement. Retain their
                    # observations for the independent actual-parent comparison.
                    if lane == 'captured' and label.startswith('pin:') and int(label[4:]) < 26:
                        assert data['detail'] is None, (label, data)
                    else:
                        verify((label,profile,lane),data,expected[label][profile][lane])
    print(f'{len(hashes)} physical prefixes ({len(incomplete)} incomplete), {len(sources)} inputs across captured and projected lanes')


if __name__ == '__main__':
    main()
