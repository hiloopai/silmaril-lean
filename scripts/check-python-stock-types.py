#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare prepared types and certified ineligible singleton bases with CPython 3.13.5."""
import argparse
import ast
import builtins
import hashlib
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import types

PINS = {
    5: '46ffb1ae3bcd58b53251700d16e72a2f4b36afa0c84be5ce569909918ffcefae',
    6: 'b5410c9e8894dbd9d30d0d2d4e59a362ad7ae75845f34ea760e42ee722f1ad1d',
}
PREFIXES = {
    5: {
        5: 'add279943022ac4faf3516208cbaea280282e35c71acfebbdf62de0f84d29ab2',
        7: '45f9c9b987b78f73b63bdfcd167d55b0cde2803387fc8dd8623a2e2c50f25b1f',
        9: 'f6b196338df06e21cc76c56317b95c852a352e86de9672a9a763b16d72a6d0bc',
        10: '1925aff47a2710c18466233bc4ff764c5cbd468a063b2341c9488ace2cbea4ae',
        11: 'b81572cc833b9cd9e991326233643efc7d598e4d8ccd8c93bddc0b516521d500',
        12: 'bdadc6218b9c4e4e263941bd266657271001eb9b47b46caa0ad42960061811e1',
        13: 'b5971e8a116c865324b46ccc087148169734c3a5ba47c9acdbea696e44f59f0c',
        14: 'f3c4aeb9ffdd3b25deb9807e6427b1a4e00f7d5e22b6a557981fe52489838d75',
        15: 'a123a5c27ed849def72bf9356e5c7b3fbdbf9b59c5e96b22baae3f526d4e879b',
        16: 'e780fc11e37fe15e48df7af210f711e13a9db8e00862569d579ab4704bcdb032',
        21: '22cdcfe1be3afbf5e4ed4151afd6a8845c8aff618e594c98a1e144b98840a627',
        23: '2c4de840a185f67451718360c5766d6549fcb0221b206ec999f820bac3e75f94',
    },
    6: {
        5: '761725086c53397b81427b6daf3bb0d267537a4bd7953f4bba76b8745735613a',
        7: 'e150ba2ace37dcbcca9ea5d1b5ca872012ea618fc91c2c82a314fa1146b92ad1',
        9: 'b52b98c8e43b96a61c0cbee4d6dbcb08a96f303c9bbd68db46bdee80258c832f',
        10: '1b15ef8dbfa9482cc35328e06369e3e41b8b25da024d2b0f354eae919f806c33',
        11: '7c6eb94337175c3685d899706d3d0804e03e204a110d2f6f0e764405deb54a83',
        12: '03f4a25eaeea19116be212370e60eafb86865b18c2b6ae7200649ec168e35df8',
        13: '8324cbc6719d1bc71bf0d56abc745b51e43d57e4192b6e6982614c59bea1b3b5',
        14: '0842d0206e443ab43bff6cbc2cb7c3dd312ea93726ae19d945a6ab7f2d48f0c5',
        19: '0b6867fdbf236502dd0f1b642e01a520ff0af0d6079b83f60b15ecdd14e8e9a6',
        21: '293be3b13f8b36122289265e2c18a8a97acc0f5b39f548a93aa31e5e48b521ae',
    },
}
NATIVE_EXPORTS = {
    'TracebackType': 'traceback', 'CodeType': 'code', 'FrameType': 'frame', 'MethodType': 'method',
}
NULLARY_ERRORS = {
    'GeneratorType': "cannot create 'generator' instances",
    'BuiltinFunctionType': "cannot create 'builtin_function_or_method' instances",
    'TracebackType': "traceback() missing required argument 'tb_next' (pos 1)",
    'FrameType': "cannot create 'frame' instances",
    'FunctionType': "function() missing required argument 'code' (pos 1)",
    'MethodType': 'method expected 2 arguments, got 0',
}
STOCK_IDENTITIES = {
    types.FunctionType: 'function class', types.GeneratorType: 'generator class', types.BuiltinFunctionType: 'builtin function class',
    slice: 'slice class', types.CellType: 'cell class',
    **{getattr(types, export): f'{name} class' for export, name in NATIVE_EXPORTS.items()},
}
SHADOW = ('GeneratorType = 19\nBuiltinFunctionType = 31\nBuiltinMethodType = 41\n' +
          ''.join(f'{export} = {50 + i}\n' for i, export in enumerate(NATIVE_EXPORTS)) +
          'FunctionType = 87\nCellType = 91\n')
NAMES = ['types', 'held', 'again', 'selected', 'marker', 'entered', 'CellType']
LEAN = r'''
private def stockClassLabel : Core.Closure.StockBuiltin → String
  | .generatorType => "generator class"
  | .builtinFunctionType => "builtin function class"
  | .tracebackType => "traceback class"
  | .codeType => "code class"
  | .frameType => "frame class"
  | .functionType => "function class"
  | .methodType => "method class"
  | .slice => "slice class"
  | .cellType => "cell class"
  | _ => "other"

private def stockTypesValue (heap : Heap) : Value → Json
  | .localModule value => toJson (if value == Core.Closure.LocalModule.stockTypes3135 then "stock types" else "local types")
  | .stockBuiltin kind => toJson (stockClassLabel kind)
  | .linkedClass cls => toJson cls.name
  | .closureCell identity =>
    toJson (match heap.lookup identity with
      | some none => "empty cell"
      | some (some _) => "bound cell"
      | none => "invalid cell")
  | .collectedTuple tuple => match Core.Closure.Dispatch.readCollectedTuple heap tuple with
    | some [.stockBuiltin kind] =>
      let label := stockClassLabel kind
      toJson (if label == "other" then "other collected tuple" else "one " ++ label)
    | _ => toJson "other collected tuple"
  | .stockObject _ => toJson "object instance"
  | .int n => toJson n
  | _ => toJson "other"

private def stockTypesView (label : String) (heap : Heap) (lookup : String → Option Value) (error : Json) : Json :=
  let saved := ["types", "held", "again", "selected", "marker", "entered", "CellType"]
  let sameTuple (left right : String) : Option Bool := do
    let .collectedTuple a ← lookup left | none
    let .collectedTuple b ← lookup right | none
    if heap.hasCollectedTuple a && heap.hasCollectedTuple b then some (a.identity == b.identity) else none
  let sameCell (left right : String) : Option Bool := do
    let .closureCell a ← lookup left | none
    let .closureCell b ← lookup right | none
    if (heap.lookup a).isSome && (heap.lookup b).isSome then some (a == b) else none
  let identity := if label.endsWith "starred_keeps_collector_alias" then
    [("tuple_identity", toJson [sameTuple "items" "retained", sameTuple "items" "selected"])]
    else if label == "empty_cell_fresh_addresses" then
      [("cell_identity", toJson [sameCell "selected" "entered", sameCell "selected" "again",
        sameCell "selected" "marker", sameCell "again" "marker"])]
    else []
  Json.mkObj ([("cells", toJson heap.next), ("error", error), ("bindings", Json.mkObj
    (saved.map fun name => (name, (lookup name).elim Json.null (stockTypesValue heap))))] ++ identity)

#guard (Core.Module.SeededCall.Namespace.empty.lookupGlobal "slice").isNone &&
  ((Seeded.legacySeed .builtin).lookupGlobal "slice").isNone &&
  ((Seeded.legacySeed .preamble).lookupGlobal "slice").isNone

private def stockTypesCheck (label mode : String) (source shadow : Source.Module) : IO Unit := do
  let manifest := match mode with
    | "none" => none
    | "shadow" => LocalModules.Manifest.check [⟨"types", "/shadow/types.py", shadow⟩]
    | _ => some LocalModules.Manifest.stockTypes3135
  if mode == "shadow" && manifest.isNone then throw (IO.userError "invalid shadow manifest")
  let result ← match compileWithLocalModules source manifest with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let base : Core.Module.SeededCall.Namespace := ⟨[], [("object", .stockObjectClass),
        ("type", .stockTypeClass), ("int", .builtin .int), ("float", .builtin .float),
        ("bool", .builtin .bool), ("NameError", .exceptionClass .nameError),
        ("AssertionError", .exceptionClass .assertionError),
        ("TypeError", .exceptionClass .typeError), ("AttributeError", .exceptionClass .attributeError)]⟩
      let base := if mode == "no_slice" then base else Seeded.stockSliceSeed base
      let stock := Seeded.linkedClassSeed base (Core.Text.ofString "__main__")
      let space := if mode == "missing" then { stock with builtins := base.builtins }
        else if mode == "noncallable" then { stock with builtins := ("__build_class__", .int 0) :: base.builtins }
        else if mode == "no_module_name" then { stock with moduleGlobals := stock.moduleGlobals.filter (·.1 != "__name__") }
        else stock
      let (events, state) := Run.runPrefix compiled.table 4096
        (.ready (Seeded.callbackSession space .empty) compiled.instructions)
      let .finished reached completion := state | throw (IO.userError (label ++ ": unsettled"))
      let error := match completion with
        | .normal => Json.null
        | .raised value => runtimeView value
        | .assertionError => errorView (.empty .assertionError)
        | other => toJson (reprStr other)
      if label == "pin_5_whole" then
        unless (reached.globals "A").isNone do throw (IO.userError "published rejected local class")
        let heap := reached.heap
        let tags := (List.range heap.next).map heap.contents
        unless tags.countP (fun | some (.closureTupleData [_]) => true | _ => false) == 1 &&
            tags.countP (fun | some (.collectedTuple _) => true | _ => false) == 9 &&
            !(tags.any (fun | some (.linkedClass _) => true | _ => false)) do
          throw (IO.userError "unexpected closure, collector or class allocation")
        match heap.contents (heap.next - 1) with
        | some (.collectedTuple tuple) =>
          unless heap.hasCollectedTuple tuple && tuple.first == .classRef .cell && tuple.rest.isEmpty do
            throw (IO.userError "final collector did not retain the exact cell class")
        | _ => throw (IO.userError "missing final collector")
      if label.startsWith "pin_6_" && !(label == "pin_6_through_5" || label == "pin_6_through_7") then
        let caught := events.filterMap fun
          | .resume (.error (.raisedInstance (.message .typeError message))) => some (text message)
          | _ => none
        let stopped := events.countP fun | .fault _ => true | _ => false
        let total := match label with
          | "pin_6_through_9" => 1 | "pin_6_through_10" => 2 | "pin_6_through_11" => 3
          | "pin_6_through_12" => 4 | "pin_6_through_13" => 5 | _ => 6
        let messages := ["cannot create 'generator' instances", "cannot create 'builtin_function_or_method' instances",
          "traceback() missing required argument 'tb_next' (pos 1)", "cannot create 'frame' instances",
          "function() missing required argument 'code' (pos 1)", "method expected 2 arguments, got 0"]
        unless caught == messages.take total && stopped == 0 do
          throw (IO.userError (label ++ ": unexpected native call trace"))
        if label == "pin_6_whole" || label == "pin_6_through_21" then
          let heap := reached.heap
          let some cells := heap.closureCells? ⟨1⟩ | throw (IO.userError "missing closure tuple")
          let whole := label == "pin_6_whole"
          unless cells.map (·.address) == [0] && heap.next == (if whole then 3 else 2) do
            throw (IO.userError "unexpected captured cell, tuple or new empty cell")
          match heap.lookup ⟨0⟩, reached.globals "CellType" with
          | some (some (.int 5)), some (.stockBuiltin .cellType) => pure ()
          | _, _ => throw (IO.userError "changed captured state or canonical cell class")
          if whole then
            match heap.lookup ⟨2⟩, events.reverse with
            | some none, .complete (.error .assertionError) :: .resume (.error .assertionError) ::
                .resume (.ok (.closureCell fresh)) :: _ =>
              unless fresh.address == 2 do throw (IO.userError "cell constructor returned a different reference")
            | _, _ => throw (IO.userError "expected a fresh empty cell return followed by the helper assertion")
      let ordinary := stockTypesView label reached.heap reached.globals error
      let seeded := Seeded.run space compiled
      let error := match seeded.completion with
        | .ok () => Json.null
        | .error (.raised (.runtime value)) => runtimeView value
        | .error (.raised value) => value.handlerInstance?.elim (toJson (reprStr value)) errorView
        | .error other => toJson (reprStr other)
      let observed := stockTypesView label seeded.heap
        (fun name => (seeded.residual.lookupGlobal name).bind Seeded.ordinaryValue?) error
      pure (Json.mkObj [("ordinary", ordinary), ("seeded", observed)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", result)]).compress)
'''


def observe(source, profile, label):
    if profile == 'shadow':
        # Independent cold stock resolution of another source file, not the Lean provider.
        with tempfile.TemporaryDirectory() as directory:
            Path(directory, 'types.py').write_text(SHADOW)
            snippet = ('import sys\nassert "types" not in sys.modules\n' +
                       f'sys.path.insert(0, {directory!r})\nspace = {{"__name__": "__main__"}}\n' +
                       f'exec({source!r}, space)\nassert space["held"].__file__.startswith({directory!r})\n' +
                       'print(space["selected"])\n')
            selected = int(subprocess.check_output([sys.executable, '-IBS', '-c', snippet], text=True))
        return dict(error=None, bindings=dict.fromkeys(NAMES) | {'held': 'local types', 'selected': selected})
    table = dict(vars(builtins))
    if profile == 'missing':
        del table['__build_class__']
    elif profile == 'noncallable':
        table['__build_class__'] = 0
    if profile == 'no_module_name':
        del table['__name__']
    if profile == 'no_slice':
        del table['slice']
    space = {'__builtins__': table}
    if profile != 'no_module_name':
        space['__name__'] = '__main__'
    error = None
    try:
        exec(compile(source, '<types profile>', 'exec'), space)
    except (AssertionError, AttributeError, ImportError, NameError, TypeError) as exc:
        error = [type(exc).__name__, str(exc)]
    def view(value):
        if value is types:
            return 'stock types'
        for cls, name in STOCK_IDENTITIES.items():
            if value is cls:
                return name
            if type(value) is tuple and len(value) == 1 and value[0] is cls:
                return 'one ' + name
        if type(value) is type and value.__module__ == '__main__':
            return value.__name__
        if type(value) is object:
            return 'object instance'
        if type(value) is types.CellType:
            try:
                value.cell_contents
            except ValueError as exc:
                assert str(exc) == 'Cell is empty'
                return 'empty cell'
            return 'bound cell'
        return value if type(value) in (int, type(None)) else 'other'
    result = dict(error=error, bindings={name: view(space.get(name)) for name in NAMES})
    if label.endswith('starred_keeps_collector_alias'):
        export = label.split('_', 1)[0]
        cls = {'builtin': types.BuiltinFunctionType, 'slice': slice, 'cell': types.CellType}.get(export)
        if cls is None:
            cls = getattr(types, export)
        assert all(type(space[name]) is tuple and space[name][0] is cls for name in ('items', 'retained', 'selected'))
        result['tuple_identity'] = [space['items'] is space['retained'], space['items'] is space['selected']]
    if label == 'empty_cell_fresh_addresses':
        result['cell_identity'] = [space[left] is space[right] for left, right in (
            ('selected', 'entered'), ('selected', 'again'), ('selected', 'marker'), ('again', 'marker'))]
        assert result['cell_identity'] == [True, False, False, False] and space['marker'].cell_contents == 5
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    assert hashlib.sha256(Path(types.__spec__.origin).read_bytes()).hexdigest() == (
        '74516af714d270b59d67e5ae5e60a02cb4ff32ecdd373e165ad1d780fbfd2c5d')
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    def definition(name, source):
        _, marker, tail = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        return 'private def ' + name + tail.replace(' : Module ', ' : Source.Module ', 1)

    held = 'import types as held\n'
    retain = 'def retain(item):\n global entered\n entered = 7\n return item\n'
    pack = 'def pack(*items): return items\n'
    normal = (None, 'both', 0)
    cases = {
        'imports_are_aliases': (held + 'import types as again\nassert held is again\n'
            'assert held.GeneratorType is again.GeneratorType\nselected = again.GeneratorType\n', 'stock', *normal),
        'reimport_restores_binding': ('import types\nheld = types\ntypes = object()\nimport types\n'
            'assert types is held\nselected = types.GeneratorType\n', 'stock', None, 'both', 1),
        'global_import_name_is_not_hook': ('__import__ = 3\n' + held + 'selected = held.GeneratorType\n', 'stock', *normal),
        'module_shadow_is_live': ('import types\nheld = types\ntypes = object()\nselected = 17\n'
            'selected = types.GeneratorType\n', 'stock', None, 'both', 1),
        'saved_alias_survives_shadow': ('import types\nheld = types\ntypes = object()\n'
            'selected = held.GeneratorType\n', 'stock', None, 'both', 1),
        'same_named_local_module_has_no_stock_provenance': (held + 'selected = held.GeneratorType\n', 'shadow', *normal),
        'generator_reaches_fixed_argument': (held + retain + 'selected = retain(held.GeneratorType)\n',
            'stock', None, 'ordinary', 0),
        'generator_reaches_collector': (held + pack + 'selected = pack(held.GeneratorType)\n', 'stock', None, 'ordinary', 1),
        'proved_deleted_member': (held + 'selected = 17\nselected = held._g\n', 'stock', *normal),
        'unmodeled_existing_export_is_not_missing': (held + 'selected = 17\nselected = held.LambdaType\n',
            'stock', 'unsupportedPreparedCall', 'both', 0),
        'cell_export_is_canonical': (held + 'import types as again\nassert held.CellType is again.CellType\n'
            'assert held.CellType is not again.GeneratorType\nselected = held.CellType\n', 'stock', *normal),
        'cell_export_requires_provenance': (held + 'selected = held.CellType\n', 'shadow', *normal),
        'cell_constructor_discard_succeeds': (held + 'selected = held.CellType\nselected()\n',
            'stock', None, 'ordinary', 1),
        'cell_inheritance_still_refused': (held + 'selected = held.CellType\nclass Child(selected): pass\n',
            'stock', 'unsupportedClass', 'both', 0),
        'unmodeled_lazy_export': (held + 'selected = held.CapsuleType\n', 'stock', 'unsupportedPreparedCall', 'both', 0),
        'missing_callee_beats_member_error': (held + 'absent(held._g)\n', 'stock', *normal),
        'member_error_beats_noncallable': (held + 'bad = 3\nbad(held._g)\n', 'stock', *normal),
        'first_argument_error_beats_member_error': (held + 'def keep(x, y): return y\nkeep(missing, held._g)\n', 'stock', *normal),
        'argument_rebind_precedes_live_member_read': (held + 'import types as again\nshadow = object()\n'
            'def switch():\n global again, marker\n again = shadow\n marker = 7\n return 0\n'
            'def keep(x, y): return y\nselected = 17\nselected = keep(switch(), again.GeneratorType)\n',
            'stock', None, 'ordinary', 1),
        'generator_nullary_rejects_exactly': (held + 'selected = held.GeneratorType\nselected()\n',
            'stock', None, 'ordinary', 0),
        'native_layout_refused': (held + 'selected = held.GeneratorType\nclass Child(selected): pass\n',
            'stock', 'unsupportedClass', 'both', 0),
        'qualified_metadata_is_not_admitted': (held + 'selected = held.__spec__\n', 'stock', 'reject', 'compile', 0),
        'from_import_not_in_stock_profile': ('from types import GeneratorType\n', 'stock', 'localImportProfile', 'compile', 0),
        'wildcard_not_in_stock_profile': ('from types import *\n', 'stock', 'localImportProfile', 'compile', 0),
        'ambient_search_refused': ('import math\n', 'stock', 'localImportProfile', 'compile', 0),
        'direct_child_refused': ('import types.unknown\n', 'stock', 'localImportProfile', 'compile', 0),
        'default_does_not_choose_stock_provenance': (held, 'none', 'localModulesRequired', 'compile', 0),
    }
    generator = held + 'selected = held.GeneratorType\n'
    local_class = '''def make():
 global marker, entered
 A = 17
 marker = 7
 phase = 7
 try:
  class A(selected):
   x = 3
   y = x
  saved = A
 except TypeError:
  assert A == 17
  saved = A
 else:
  phase = 8
 entered = saved
 marker = phase
make()
'''
    reraise = local_class.replace('  saved = A\n else:', '  raise\n else:')
    body_failure = reraise.replace('y = x', 'y = missing_body')
    starred = reraise.replace('A(selected)', 'A(*items)')
    cases.update({
        'base_caught_without_publication': (generator + local_class, 'stock', *normal),
        'base_reraise_exact': (generator + reraise, 'stock', *normal),
        'base_body_error_wins': (generator + body_failure, 'stock', *normal),
        'base_missing_module_name_wins': (generator + body_failure, 'no_module_name', *normal),
        'base_missing_builder_wins_over_missing_header': (reraise, 'missing', *normal),
        'base_noncallable_builder_wins_over_body': (generator + body_failure, 'noncallable', *normal),
        'base_header_error_wins_over_noncallable_builder': (body_failure, 'noncallable', *normal),
        'base_expansion_error_wins_over_noncallable_builder': ('items = 4\n' + starred, 'noncallable', *normal),
        'base_reached_filter_does_not_match': (generator + 'TypeError = NameError\n' + reraise, 'stock', *normal),
        'base_invalid_filter_replaces_pending_error': (generator + 'TypeError = 4\n' + reraise, 'stock', *normal),
        'base_starred_saved_alias_after_rebind': (generator + pack + 'items = pack(selected)\nretained = items\n'
            'items = 4\nselected = 19\nheld = 23\n' + starred.replace('*items', '*retained'), 'stock', None, 'ordinary', 1),
        'base_shadowed_with_same_spelling_is_eligible': (generator + 'class generator: pass\nselected = generator\n' +
            local_class, 'stock', None, 'both', 2),
        'base_unverified_ineligible_type_refused': ('selected = bool\n' + local_class, 'stock', 'unsupportedClass', 'both', 0),
        'base_pair_left_generator_refused': (generator + pack + 'items = pack(selected, object)\n' + starred,
            'stock', 'unsupportedClass', 'ordinary', 1),
        'base_pair_right_generator_refused': (generator + pack + 'items = pack(object, selected)\n' + starred,
            'stock', 'unsupportedClass', 'ordinary', 1),
        'base_explicit_metaclass_refused': (generator + local_class.replace('A(selected)', 'A(selected, metaclass=type)'),
            'stock', 'bodyShape', 'compile', 0),
    })
    builtin = held + 'selected = held.BuiltinFunctionType\n'
    cases.update({
        'builtin_alias_identity': (held + 'import types as again\n'
            'assert held.BuiltinFunctionType is again.BuiltinMethodType\n'
            'assert held.BuiltinMethodType is not again.GeneratorType\n'
            'selected = again.BuiltinMethodType\n', 'stock', *normal),
        'builtin_alias_live_after_rebind': (held + 'import types as again\nheld = 23\n'
            'selected = again.BuiltinFunctionType\n', 'stock', *normal),
        'builtin_read_rebound_receiver_errors': (builtin + 'held = object()\n'
            'selected = held.BuiltinMethodType\n', 'stock', None, 'both', 1),
        'builtin_shadow_has_own_export': (held + 'selected = held.BuiltinFunctionType\n', 'shadow', *normal),
        'builtin_class_round_trips_through_collector': (held + pack + 'selected = pack(held.BuiltinMethodType)\n',
            'stock', None, 'ordinary', 1),
        'builtin_caught_without_publication': (builtin + local_class, 'stock', *normal),
        'builtin_reraise_exact': (builtin + reraise, 'stock', *normal),
        'builtin_body_error_wins': (builtin + body_failure, 'stock', *normal),
        'builtin_reached_filter_does_not_match': (builtin + 'TypeError = NameError\n' + reraise, 'stock', *normal),
        'builtin_starred_keeps_collector_alias': (held + pack + 'selected = pack(held.BuiltinMethodType)\n'
            'items = selected\nretained = items\nselected = pack(held.BuiltinFunctionType)\nheld = 23\n' +
            starred.replace('*items', '*retained').replace('  raise\n', '  saved = A\n'),
            'stock', None, 'ordinary', 2),
        'builtin_shadowed_with_same_spelling_is_eligible': (builtin + 'class builtin_function_or_method: pass\n'
            'selected = builtin_function_or_method\n' + local_class, 'stock', None, 'both', 2),
        'builtin_nullary_rejects_exactly': (builtin + 'selected()\n', 'stock', None, 'ordinary', 0),
        'builtin_module_class_refused': (builtin + 'class Child(selected): pass\n', 'stock', 'unsupportedClass', 'both', 0),
        'builtin_explicit_metaclass_refused': (builtin + local_class.replace('A(selected)', 'A(selected, metaclass=type)'),
            'stock', 'bodyShape', 'compile', 0),
        'builtin_mixed_left_refused': (builtin + pack + 'items = pack(selected, object)\n' + starred,
            'stock', 'unsupportedClass', 'ordinary', 1),
        'builtin_mixed_right_refused': (builtin + pack + 'items = pack(object, selected)\n' + starred,
            'stock', 'unsupportedClass', 'ordinary', 1),
        'builtin_mixed_ineligible_pair_refused': (builtin + pack + 'items = pack(held.GeneratorType, selected)\n' + starred,
            'stock', 'unsupportedClass', 'ordinary', 1),
    })
    cases['earlier_argument_rebinds_later_native_receiver'] = (held + 'import types as again\nshadow = object()\n'
        'def switch():\n global again, marker\n again = shadow\n marker = 7\n return 0\n'
        'def keep(x, y): return y\nselected = held.TracebackType\nselected = keep(switch(), again.MethodType)\n',
        'stock', None, 'ordinary', 1)
    for export, name in NATIVE_EXPORTS.items():
        token = held + f'selected = held.{export}\n'
        cases.update({
            f'{export}_alias_identity': (held + 'import types as again\n' +
                f'assert held.{export} is again.{export}\nassert held.{export} is not again.BuiltinMethodType\n'
                f'selected = again.{export}\n', 'stock', *normal),
            f'{export}_saved_module_alias': (held + 'import types as again\nheld = 23\n' +
                f'selected = again.{export}\n', 'stock', *normal),
            f'{export}_rebinding_error_before_dispatch': (token + retain + 'held = object()\n' +
                f'selected = retain(held.{export})\n', 'stock', None, 'both', 1),
            f'{export}_shadow_has_own_export': (held + f'selected = held.{export}\n', 'shadow', *normal),
            f'{export}_singleton_caught': (token + local_class, 'stock', *normal),
            f'{export}_reraise_exact': (token + reraise, 'stock', *normal),
            f'{export}_late_body_error': (token + body_failure, 'stock', *normal),
            f'{export}_live_filter': (token + 'TypeError = NameError\n' + reraise, 'stock', *normal),
            f'{export}_starred_keeps_collector_alias': (held + pack + f'selected = pack(held.{export})\n'
                'items = selected\nretained = items\n' + f'selected = pack(held.{export})\nheld = 23\n' +
                starred.replace('*items', '*retained').replace('  raise\n', '  saved = A\n'),
                'stock', None, 'ordinary', 2),
            f'{export}_same_spelling_eligible': (token + f'class {name}: pass\nselected = {name}\n' +
                local_class, 'stock', None, 'both', 2),
            f'{export}_nullary_call': (token + 'selected()\n', 'stock',
                None if export in NULLARY_ERRORS else 'unsupportedPreparedCall', 'ordinary', 0),
            f'{export}_mixed_vector_refused': (token + pack + 'items = pack(selected, object)\n' + starred,
                'stock', 'unsupportedClass', 'ordinary', 1),
            f'{export}_module_class_refused': (token + 'class Child(selected): pass\n', 'stock', 'unsupportedClass', 'both', 0),
        })
    slice_token = 'selected = slice\n'
    cases.update({
        'slice_bare_builtin_lookup': (slice_token, 'none', *normal),
        'slice_absent_without_opt_in': ('selected = 7\n' + slice_token, 'no_slice', *normal),
        'slice_module_binding_wins': ('slice = 29\n' + slice_token, 'stock', *normal),
        'slice_global_none_shadows_token': ('slice = None\n' + reraise.replace('A(selected)', 'A(slice)'),
            'stock', *normal),
        'slice_same_spelling_eligible': ('class slice: pass\n' + slice_token + local_class,
            'stock', None, 'both', 2),
        'slice_saved_alias_reraise_exact': (slice_token + 'slice = object\n' + reraise, 'stock', *normal),
        'slice_caught_without_publication': (slice_token + local_class, 'stock', *normal),
        'slice_late_body_wins': (slice_token + body_failure, 'stock', *normal),
        'slice_live_filter_mismatch': (slice_token + 'TypeError = NameError\n' + reraise, 'stock', *normal),
        'slice_starred_keeps_collector_alias': (pack + 'selected = pack(slice)\nitems = selected\nretained = items\n'
            'selected = pack(slice)\nslice = object\n' +
            starred.replace('*items', '*retained').replace('  raise\n', '  saved = A\n'),
            'stock', None, 'ordinary', 2),
        'slice_constructor_refused': (slice_token + 'selected(1, 3)\n', 'stock', 'unsupportedPreparedCall', 'ordinary', 0),
        'slice_module_class_refused': ('class Outer(slice): pass\n', 'stock', 'unsupportedClass', 'both', 0),
        'slice_mixed_vector_refused': (pack + 'items = pack(object, slice)\n' + starred,
            'stock', 'unsupportedClass', 'ordinary', 1),
        'slice_not_a_types_export': (held + 'selected = held.SliceType\n', 'stock', 'unsupportedPreparedCall', 'both', 0),
        'slice_skips_argument_after_missing_callee': ('absent(slice)\n', 'no_slice', *normal),
        'slice_missing_argument_wins_over_noncallable': ('bad = 4\nbad(slice)\n', 'no_slice', *normal),
        'slice_live_argument_reads_after_earlier_rebind': ('def switch():\n global slice, marker\n'
            ' slice = 19\n marker = 7\n return 0\n'
            'def keep(first, second): return second\nselected = keep(switch(), slice)\n',
            'stock', None, 'ordinary', 0),
    })
    observed_cell = '''def factory():
 x = 5
 def capture(): return x
 return capture
selected = factory().__closure__[0].__class__
'''
    replace_filter = reraise.removesuffix('make()\n') + 'TypeError = NameError\nmake()\n'
    cases.update({
        'cell_observed_caught_without_publication': (observed_cell + local_class, 'stock', None, 'ordinary', 2),
        'cell_observed_reraise_exact': (observed_cell + reraise, 'stock', None, 'ordinary', 2),
        'cell_observed_body_error_wins': (observed_cell + body_failure, 'stock', None, 'ordinary', 2),
        'cell_observed_module_name_error_wins': (observed_cell + body_failure, 'no_module_name', None, 'ordinary', 2),
        'cell_observed_filter_lookup_is_live': (observed_cell + replace_filter, 'stock', None, 'ordinary', 2),
        'cell_observed_invalid_filter_is_live': (observed_cell + replace_filter.replace('TypeError = NameError', 'TypeError = 4'),
            'stock', None, 'ordinary', 2),
        'cell_starred_keeps_collector_alias': (observed_cell + pack + 'items = pack(selected)\nretained = items\n'
            'selected = pack(selected)\n' + starred.replace('*items', '*retained').replace('  raise\n', '  saved = A\n'),
            'stock', None, 'ordinary', 4),
        'cell_saved_class_alias_survives_rebinding': (observed_cell + pack + 'old = selected\nclass cell: pass\n'
            'selected = cell\nitems = pack(old)\n' + starred, 'stock', None, 'ordinary', 4),
        'cell_same_spelling_is_eligible': (observed_cell + 'class cell: pass\nselected = cell\n' + local_class,
            'stock', None, 'ordinary', 4),
        'cell_token_from_export_also_rejected': (held + 'selected = held.CellType\n' + reraise, 'stock', *normal),
        'cell_mixed_vector_refused': (observed_cell + pack + 'items = pack(selected, object)\n' + starred,
            'stock', 'unsupportedClass', 'ordinary', 3),
    })
    protected = '''def probe(callee):
 global marker, entered
 marker = 7
 try:
  callee()
  assert False
 except TypeError:
  saved = 8
 else:
  saved = 9
 entered = saved
probe(selected)
'''
    native_reraise = protected.replace('  saved = 8', '  raise')
    before_probe = native_reraise.removesuffix('probe(selected)\n')
    cases.update({
        'generator_protected_caught': (generator + protected, 'stock', None, 'ordinary', 0),
        'builtin_protected_caught': (builtin + protected, 'stock', None, 'ordinary', 0),
        'generator_protected_reraise_exact': (generator + native_reraise, 'stock', None, 'ordinary', 0),
        'builtin_protected_reraise_exact': (builtin + native_reraise, 'stock', None, 'ordinary', 0),
        'builtin_method_alias_protected_reraise_exact': (held + 'selected = held.BuiltinMethodType\n' + native_reraise,
            'stock', None, 'ordinary', 0),
        'generator_filter_lookup_is_live': (generator + before_probe + 'TypeError = NameError\nprobe(selected)\n',
            'stock', None, 'ordinary', 0),
        'generator_filter_invalid_is_live': (generator + before_probe + 'TypeError = 4\nprobe(selected)\n',
            'stock', None, 'ordinary', 0),
        'generator_saved_alias_survives_rebinding': (generator + 'old = selected\nselected = 4\n' +
            native_reraise.replace('probe(selected)', 'probe(old)'), 'stock', None, 'ordinary', 0),
        'live_replacement_not_the_stock_token': (generator + 'def generator():\n global marker\n marker = 6\n return 0\n'
            'selected = generator\nselected()\n', 'stock', None, 'ordinary', 0),
        'same_spelled_user_class_is_callable': (generator + 'class generator: pass\nselected = generator\nselected()\n',
            'stock', None, 'ordinary', 3),
        'native_saved_destination_on_error': (generator + 'entered = 17\nentered = selected()\n',
            'stock', None, 'ordinary', 0),
        'native_missing_operand_wins': (generator + 'selected(missing)\n', 'stock', None, 'ordinary', 0),
        'native_nonempty_refused': (generator + 'selected(4)\n', 'stock', 'unsupportedPreparedCall', 'ordinary', 0),
        'native_positional_effect_before_refusal': (generator + 'def swap():\n global selected, marker\n selected = 4\n'
            ' marker = 7\n return 4\nselected(swap())\n', 'stock', 'unsupportedPreparedCall', 'ordinary', 0),
        'native_keyword_call_out_of_profile': (generator + 'selected(extra=4)\n', 'stock', 'reject', 'compile', 0),
        'cell_call_is_not_a_signature_rejection': (held + 'selected = held.CellType\n' + protected,
            'stock', None, 'ordinary', 1),
        'code_call_out_of_profile': (held + 'selected = held.CodeType\n' + protected,
            'stock', 'unsupportedPreparedCall', 'ordinary', 0),
        'shadow_FunctionType_keeps_own_export': (held + 'selected = held.FunctionType\n', 'shadow', *normal),
        'module_function_type_identity': (held + 'import types as again\n'
            'assert held.FunctionType is again.FunctionType\nassert held.FunctionType is not again.MethodType\n'
            'selected = held.FunctionType\n', 'stock', *normal),
        'traceback_lookup_beats_operand': (held + 'unknown(missing)\n', 'stock', None, 'ordinary', 0),
        'traceback_positional_effect_before_refusal': (held + 'selected = held.TracebackType\ndef swap():\n'
            ' global selected, marker\n selected = 4\n marker = 7\n return 4\nselected(swap())\n',
            'stock', 'unsupportedPreparedCall', 'ordinary', 0),
        'traceback_keyword_call_out_of_profile': (held + 'selected = held.TracebackType\nselected(tb_next=None)\n',
            'stock', 'reject', 'compile', 0),
        'same_spelled_user_function_is_callable': (held + 'selected = held.FunctionType\ndef function():\n'
            ' global marker\n marker = 6\n return 0\nselected = function\nselected()\n',
            'stock', None, 'ordinary', 0),
        'same_spelled_user_traceback_class_is_callable': (held + 'selected = held.TracebackType\n'
            'class traceback: pass\nselected = traceback\nselected()\n', 'stock', None, 'ordinary', 3),
    })
    cell_call = held + 'CellType = held.CellType\n'
    capture = ('def factory():\n x = 5\n def get(): return x\n return get\ngetter = factory()\n'
               'marker = getter.__closure__[0]\nCellType = getter.__closure__[0].__class__\n')
    protected_cell = protected.replace('probe(selected)', 'probe(CellType)').replace('except TypeError:', 'except Filter:')
    def with_cell_filter(filter_value):
        return protected_cell.replace('probe(CellType)\n', f'Filter = {filter_value}\nprobe(CellType)\n')
    cases.update({
        'empty_cell_fresh_addresses': (capture + 'selected = CellType()\nagain = CellType()\nentered = selected\n',
            'stock', None, 'ordinary', 4),
        'empty_cell_successful_binding': (cell_call + 'selected = CellType()\n', 'stock', None, 'ordinary', 1),
        'empty_cell_binding_survives_later_error': (cell_call + 'selected = CellType()\n' + with_cell_filter('TypeError'),
            'stock', None, 'ordinary', 2),
        'empty_cell_filter_is_live': (cell_call + with_cell_filter('AssertionError'), 'stock', None, 'ordinary', 1),
        'empty_cell_filter_invalid': (cell_call + with_cell_filter('4'), 'stock', None, 'ordinary', 1),
        'empty_cell_filter_lookup_error': (cell_call + protected_cell, 'stock', None, 'ordinary', 1),
        'empty_cell_reraise_assertion': (cell_call + with_cell_filter('AssertionError').replace('saved = 8', 'raise'),
            'stock', None, 'ordinary', 1),
        'empty_cell_saved_callee_survives_rebind': (cell_call + 'alias = CellType\nCellType = 7\nselected = alias()\n',
            'stock', None, 'ordinary', 1),
        'empty_cell_rebound_callee_is_not_stock': (cell_call + 'def cell(): return 17\nCellType = cell\nselected = CellType()\n',
            'stock', None, 'ordinary', 0),
        'empty_cell_same_spelled_class_is_not_stock': (cell_call + 'class cell: pass\nCellType = cell\nCellType()\n',
            'stock', None, 'ordinary', 3),
        'empty_cell_native_operand_error_first': (cell_call + 'selected = 17\nselected = CellType(missing)\n',
            'stock', None, 'ordinary', 0),
        'empty_cell_literal_none_outside_compiler': (cell_call + 'CellType(None)\n',
            'stock', 'callOperand', 'compile', 0),
        'empty_cell_bound_literal_none_still_refused': (cell_call + 'selected = 17\nselected = CellType(None)\n',
            'stock', 'unsupportedPreparedCall', 'ordinary', 0),
        'empty_cell_nonempty_refused': (cell_call + 'payload = None\nselected = 17\nselected = CellType(payload)\n',
            'stock', 'unsupportedPreparedCall', 'ordinary', 0),
        'empty_cell_operand_effect_before_refusal': (cell_call + 'selected = 17\ndef swap():\n'
            ' global CellType, marker\n CellType = 4\n marker = 7\n return 4\nselected = CellType(swap())\n',
            'stock', 'unsupportedPreparedCall', 'ordinary', 0),
        'empty_cell_keyword_refused': (cell_call + 'selected = CellType(contents=None)\n', 'stock', 'reject', 'compile', 0),
    })
    for export in ('TracebackType', 'FrameType', 'FunctionType', 'MethodType'):
        select = held + f'selected = held.{export}\n'
        for suffix, body, expected in (
            ('caught', protected, None),
            ('reraise', native_reraise, None),
            ('filter_miss', before_probe + 'TypeError = NameError\nprobe(selected)\n', None),
            ('filter_invalid', before_probe + 'TypeError = 4\nprobe(selected)\n', None),
            ('alias', 'old = selected\nselected = 4\n' + native_reraise.replace('probe(selected)', 'probe(old)'), None),
            ('dest', 'entered = 17\nentered = selected()\n', None),
            ('operand_wins', 'selected(missing)\n', None),
            ('positional_refusal', 'selected(4)\n', 'unsupportedPreparedCall'),
        ):
            cases[f'nullary_{export}_{suffix}'] = (select + body, 'stock', expected, 'ordinary', 0)
    for number, sha in PINS.items():
        raw = (args.corpus / f'tests/python/programs/original/k-python/programs/testclasses{number}.py').read_bytes()
        assert hashlib.sha256(raw).hexdigest() == sha
        for end, digest in PREFIXES[number].items():
            prefix = b''.join(raw.splitlines(keepends=True)[:end])
            assert hashlib.sha256(prefix).hexdigest() == digest
            if end <= 7:
                expected, runner, cells = normal
            elif number == 5 and end == 9:
                expected, runner, cells = None, 'ordinary', 1
            elif number == 5 and end == 23:
                expected, runner, cells = None, 'ordinary', 10
            elif number == 5 and 10 <= end <= 16:
                expected, runner, cells = None, 'ordinary', end - 8
            elif number == 5:
                expected, runner, cells = None, 'ordinary', 8
            else:
                expected, runner, cells = None, 'ordinary', 2 if end == 21 else 0
            cases[f'pin_{number}_through_{end}'] = (prefix.decode('ascii'), 'stock', expected, runner, cells)
            if number == 5 and end == 16:
                cases['pin_5_through_16_no_slice'] = (prefix.decode('ascii'), 'no_slice', None, 'ordinary', 7)
        expected, runner, cells = None, 'ordinary', 11 if number == 5 else 3
        cases[f'pin_{number}_whole'] = (raw.decode('ascii'), 'stock', expected, runner, cells)
        cases[f'pin_{number}_whole_without_profile'] = (raw.decode('ascii'), 'none',
            'localModulesRequired', 'compile', 0)
        if number == 5:
            cases['pin_5_whole_no_slice'] = (raw.decode('ascii'), 'no_slice', None, 'ordinary', 7)
    stock, snippets = {}, []
    for index, (label, (source, profile, _, _, _)) in enumerate(cases.items()):
        stock[label] = observe(source, profile, label)
        snippets.append('section\nopen Source\n' + definition(f'types_{index}', source) +
                        f'\n#eval stockTypesCheck "{label}" "{profile}" types_{index} shadowSource\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + LEAN +
        '\nsection\nopen Source\n' + definition('shadowSource', SHADOW) + '\nend\n', snippets)
    assert rows.keys() == cases.keys()
    for label, row in rows.items():
        _, _, expected, runner, cells = cases[label]
        if label in ('cell_constructor_discard_succeeds', 'empty_cell_successful_binding'):
            assert row['seeded']['error'].endswith('.ModuleFailure.unsupported'), row
            assert row['seeded']['cells'] == 0, row
        if label.startswith('pin_6_') and label not in (
                'pin_6_through_5', 'pin_6_through_7', 'pin_6_whole_without_profile'):
            assert row['seeded']['error'].endswith('.ModuleFailure.unsupported'), row
            seed_bindings = dict(row['ordinary']['bindings'], CellType=None)
            assert row['seeded']['cells'] == 0 and row['seeded']['bindings'] == seed_bindings, row
        if runner == 'compile':
            assert 'rejected' in row and (expected == 'reject' or expected in row['rejected']), (label, row, expected)
            continue
        for kind in ('ordinary', 'seeded') if runner == 'both' else ('ordinary',):
            assert kind in row, (label, kind, row)
            result = dict(row[kind])
            assert result.pop('cells') == cells, (label, kind, row)
            if expected:
                fault = result.pop('error')
                assert isinstance(fault, str) and (expected in fault or (kind == 'seeded' and
                    fault.endswith('.ModuleFailure.unsupported'))), (label, kind, row, expected)
                if label.startswith('pin_'):
                    assert result['bindings']['types'] == 'stock types', (label, kind, row)
                    assert result['bindings']['CellType'] == ('cell class' if label == 'pin_6_whole' else None), row
                if label == 'unmodeled_existing_export_is_not_missing':
                    assert result['bindings']['selected'] == 17, row
                if label in ('native_positional_effect_before_refusal', 'traceback_positional_effect_before_refusal'):
                    assert result['bindings']['marker'] == 7 and result['bindings']['selected'] == 4, row
                if label in ('empty_cell_nonempty_refused', 'empty_cell_bound_literal_none_still_refused',
                             'empty_cell_operand_effect_before_refusal'):
                    assert result['bindings']['selected'] == 17, row
                if label == 'empty_cell_operand_effect_before_refusal':
                    assert result['bindings']['CellType'] == 4 and result['bindings']['marker'] == 7, row
                if label == 'code_call_out_of_profile':
                    assert result['bindings']['marker'] == 7 and result['bindings']['entered'] is None, row
                if label.startswith(('base_', 'builtin_mixed_')) or label.endswith('_mixed_vector_refused'):
                    assert result['bindings']['marker'] == 7 and result['bindings']['entered'] is None, row
            else:
                reference = stock[label]
                if label == 'base_noncallable_builder_wins_over_body':
                    # The existing builder profile retains the defined notCallable tag.
                    assert stock[label]['error'] == ['TypeError', "'int' object is not callable"]
                    reference = dict(reference, error='Silmaril.Languages.Python.Core.Closure.RuntimeError.notCallable')
                if label in ('base_invalid_filter_replaces_pending_error', 'cell_observed_invalid_filter_is_live',
                              'generator_filter_invalid_is_live') or label.endswith('_filter_invalid'):
                    assert stock[label]['error'] == ['TypeError', 'catching classes that do not inherit from BaseException is not allowed']
                    reference = dict(reference, error='Silmaril.Languages.Python.Core.Closure.RuntimeError.invalidHandlerClass')
                assert result == reference, (label, kind, result, reference)
    exact = ['TypeError', "type 'generator' is not an acceptable base type"]
    for label in ('base_reraise_exact', 'base_starred_saved_alias_after_rebind', 'base_reached_filter_does_not_match'):
        assert stock[label]['error'] == exact, stock[label]
    assert stock['base_caught_without_publication']['bindings']['entered'] == 17
    assert stock['base_caught_without_publication']['bindings']['marker'] == 7
    assert stock['base_shadowed_with_same_spelling_is_eligible']['bindings']['marker'] == 8
    assert stock['base_body_error_wins']['error'] == ['NameError', "name 'missing_body' is not defined"]
    assert stock['base_missing_module_name_wins']['error'] == ['NameError', "name '__name__' is not defined"]
    assert stock['base_shadowed_with_same_spelling_is_eligible']['bindings']['entered'] == 'A'
    builtin_exact = ['TypeError', "type 'builtin_function_or_method' is not an acceptable base type"]
    assert stock['builtin_reraise_exact']['error'] == stock['builtin_reached_filter_does_not_match']['error'] == builtin_exact
    assert stock['builtin_body_error_wins']['error'] == ['NameError', "name 'missing_body' is not defined"]
    for label in ('builtin_caught_without_publication', 'builtin_starred_keeps_collector_alias'):
        assert stock[label]['bindings']['entered'] == 17 and stock[label]['bindings']['marker'] == 7
    assert stock['builtin_starred_keeps_collector_alias']['tuple_identity'] == [True, False]
    assert stock['builtin_shadowed_with_same_spelling_is_eligible']['bindings']['entered'] == 'A'
    assert stock['builtin_shadowed_with_same_spelling_is_eligible']['bindings']['marker'] == 8
    generator_error = ['TypeError', "cannot create 'generator' instances"]
    builtin_error = ['TypeError', "cannot create 'builtin_function_or_method' instances"]
    for label in ('generator_nullary_rejects_exactly', 'generator_protected_reraise_exact',
                  'generator_filter_lookup_is_live', 'generator_saved_alias_survives_rebinding',
                  'native_saved_destination_on_error', 'native_nonempty_refused', 'native_positional_effect_before_refusal'):
        assert stock[label]['error'] == generator_error, label
    for label in ('builtin_nullary_rejects_exactly', 'builtin_protected_reraise_exact',
                  'builtin_method_alias_protected_reraise_exact'):
        assert stock[label]['error'] == builtin_error, label
    for label in ('generator_protected_caught', 'builtin_protected_caught'):
        assert stock[label]['error'] is None and stock[label]['bindings']['entered'] == 8
    assert stock['native_saved_destination_on_error']['bindings']['entered'] == 17
    assert stock['native_missing_operand_wins']['error'] == ['NameError', "name 'missing' is not defined"]
    assert stock['cell_call_is_not_a_signature_rejection']['error'] == ['AssertionError', '']
    assert stock['empty_cell_binding_survives_later_error']['bindings']['selected'] == 'empty cell'
    assert stock['empty_cell_binding_survives_later_error']['error'] == ['AssertionError', '']
    assert stock['empty_cell_reraise_assertion']['error'] == ['AssertionError', '']
    assert stock['empty_cell_filter_is_live']['bindings']['entered'] == 8
    assert stock['empty_cell_filter_lookup_error']['error'] == ['NameError', "name 'Filter' is not defined"]
    assert stock['empty_cell_native_operand_error_first']['error'] == ['NameError', "name 'missing' is not defined"]
    assert stock['empty_cell_nonempty_refused']['bindings']['selected'] == 'bound cell'
    assert stock['traceback_lookup_beats_operand']['error'] == ['NameError', "name 'unknown' is not defined"]
    for export in ('TracebackType', 'FrameType', 'FunctionType', 'MethodType'):
        prefix = f'nullary_{export}_'
        exact_call = ['TypeError', NULLARY_ERRORS[export]]
        for suffix in ('reraise', 'filter_miss', 'alias', 'dest'):
            assert stock[prefix + suffix]['error'] == exact_call
        assert stock[prefix + 'reraise']['bindings']['marker'] == 7
        assert stock[prefix + 'dest']['bindings']['entered'] == 17
        assert stock[prefix + 'caught']['error'] is None and stock[prefix + 'caught']['bindings']['entered'] == 8
        assert stock[prefix + 'operand_wins']['error'] == ['NameError', "name 'missing' is not defined"]
    for export, name in NATIVE_EXPORTS.items():
        error = ['TypeError', f"type '{name}' is not an acceptable base type"]
        assert stock[f'{export}_reraise_exact']['error'] == stock[f'{export}_live_filter']['error'] == error
        assert stock[f'{export}_late_body_error']['error'] == ['NameError', "name 'missing_body' is not defined"]
        stopped = stock[f'{export}_rebinding_error_before_dispatch']
        assert stopped['error'] == ['AttributeError', f"'object' object has no attribute '{export}'"]
        assert stopped['bindings']['entered'] is None and stopped['bindings']['selected'] == f'{name} class'
        assert stock[f'{export}_same_spelling_eligible']['bindings']['entered'] == 'A'
        assert stock[f'{export}_same_spelling_eligible']['bindings']['marker'] == 8
        assert stock[f'{export}_starred_keeps_collector_alias']['tuple_identity'] == [True, False]
        for label in ('singleton_caught', 'starred_keeps_collector_alias'):
            assert stock[f'{export}_{label}']['bindings']['entered'] == 17
            assert stock[f'{export}_{label}']['bindings']['marker'] == 7
    slice_error = ['TypeError', "type 'slice' is not an acceptable base type"]
    assert stock['slice_saved_alias_reraise_exact']['error'] == stock['slice_live_filter_mismatch']['error'] == slice_error
    assert stock['slice_late_body_wins']['error'] == ['NameError', "name 'missing_body' is not defined"]
    assert stock['slice_global_none_shadows_token']['error'] == ['TypeError', 'NoneType takes no arguments']
    assert stock['slice_same_spelling_eligible']['bindings']['entered'] == 'A'
    assert stock['slice_same_spelling_eligible']['bindings']['marker'] == 8
    assert stock['slice_starred_keeps_collector_alias']['tuple_identity'] == [True, False]
    for label in ('slice_caught_without_publication', 'slice_starred_keeps_collector_alias'):
        assert stock[label]['bindings']['entered'] == 17 and stock[label]['bindings']['marker'] == 7
    assert stock['slice_constructor_refused']['error'] is None
    assert stock['pin_5_through_16_no_slice']['error'] == ['NameError', "name 'slice' is not defined"]
    assert stock['pin_5_whole_no_slice'] == stock['pin_5_through_16_no_slice']
    assert stock['pin_5_through_23']['bindings']['CellType'] == 'cell class'
    cell_error = ['TypeError', "type 'cell' is not an acceptable base type"]
    for label in ('cell_observed_reraise_exact', 'cell_observed_filter_lookup_is_live',
                  'cell_token_from_export_also_rejected', 'cell_saved_class_alias_survives_rebinding'):
        assert stock[label]['error'] == cell_error and stock[label]['bindings']['marker'] == 7
    assert stock['cell_observed_body_error_wins']['error'] == ['NameError', "name 'missing_body' is not defined"]
    assert stock['cell_observed_module_name_error_wins']['error'] == ['NameError', "name '__name__' is not defined"]
    for label in ('cell_observed_caught_without_publication', 'cell_starred_keeps_collector_alias'):
        assert stock[label]['bindings']['entered'] == 17 and stock[label]['bindings']['marker'] == 7
    assert stock['cell_starred_keeps_collector_alias']['tuple_identity'] == [True, False]
    assert stock['cell_same_spelling_is_eligible']['bindings']['entered'] == 'A'
    assert stock['cell_same_spelling_is_eligible']['bindings']['marker'] == 8
    assert stock['pin_5_whole']['error'] is None and stock['pin_5_whole']['bindings']['CellType'] == 'cell class'
    assert stock['pin_6_whole']['error'] == ['AssertionError', '']
    args.output.write_text(json.dumps(dict(stock=stock, lean=rows, pins=PINS, prefixes=PREFIXES),
                                      indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} stock types provenance, identity, live lookup, ineligible base phase and exact prefix comparisons')


if __name__ == '__main__':
    main()
