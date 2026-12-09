#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check linked list allocation and stock append against CPython 3.13.5."""

import ast
from pathlib import Path
import runpy
import sys
import textwrap

ROOT = Path(__file__).resolve().parents[1]
PEER = runpy.run_path(str(ROOT / 'scripts/check-python-linked-name-augment.py'))
REPLAY = PEER['REPLAY']
LEAN = PEER['LEAN'].replace('  if profile == "builtin" then', '''  if profile == "stock" then
    Seeded.linkedClassSeed ⟨[], [("object", .stockObjectClass), ("type", .stockTypeClass),
      ("list", .builtin .list)]⟩ (Core.Text.ofString "__main__")
  else if profile == "iterator" then
    ⟨[], [("iter", .builtin (.iterator .iter)), ("next", .builtin (.iterator .next))]⟩
  else if profile == "builtin" then''').replace('private def outcome', r'''
private def listElement : Core.Module.TupleDispatch.Element → Json
  | .text value => toJson (String.ofList (value.points.map (fun p => Char.ofNat p.toNat)))
  | other => viewElement other

private def allocations (heap : Core.Closure.Heap) : Nat :=
  ((List.range heap.next).filter fun n => match heap.contents n with
    | some (.flatList object) | some (.flatListData object _) | some (.nestedListData object _) => object.address == n
    | _ => false).length

private def lists (heap : Core.Closure.Heap) (lookup : String → Option Core.Closure.Value) : Json :=
  Json.mkObj (names.map fun name => (name, match lookup name with
    | some (.flatList object) => Json.mkObj [("identity", toJson object.address),
        ("items", toJson ((heap.flatListContents? object).map (·.map listElement)))]
    | _ => Json.null))

private def outcome''').replace('("enters", toJson enters)',
    '("enters", toJson enters), ("lists", lists reached.heap reached.globals), '
    '("allocations", toJson (allocations reached.heap))').replace(
    '("receipts", toJson (run.calls.map',
    '("lists", lists run.heap (fun n => (run.residual.lookupGlobal n).bind Seeded.ordinaryValue?)),\n'
    '        ("receipts", toJson (run.calls.map') + r'''
private def observeCapturedBuilder (tag : String) (present : Bool) (source : Source.Module) : IO Unit := do
  let data := match compile source with
    | .error error => Json.mkObj [("compiler", toJson (reprStr error))]
    | .ok compiled =>
      let buildKey : Core.Module.Dictionary.Atom := .text (Core.Text.ofString "__build_class__")
      let entries : List (Core.Module.Dictionary.Atom × Core.Module.Dictionary.NamespaceValue) :=
        if present then [(buildKey, .atom (.int 17))] else []
      let (identity, heap) := Core.Closure.Heap.empty.allocate (.namespaceDictionaryData entries)
      let run := Seeded.runWithFrameBuiltins (supplied "stock") compiled heap ⟨identity.address⟩
      Json.mkObj [("completion", toJson (reprStr run.completion)),
        ("noAllocation", toJson (viewHeap run.heap == viewHeap heap)), ("noReceipt", toJson run.calls.isEmpty)]
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson tag), ("data", data)]).compress)
'''
CONTROLS = {
    'fresh_and_aliased': (None, 2, 1, '''
        def f():
            global x, global_x, marker
            a = [1, 's', True, None]
            b = [1, 's', True, None]
            x = a
            global_x = b
            marker = x
            a.append(-2)
        f()
    '''),
    'loop_and_cleanup': (None, 1, 1, '''
        def f():
            global x
            x = []
            try:
                for c in 'ab':
                    x.append(c)
            finally:
                x.append(None)
        f()
    '''),
    'unbound_receiver_masks_argument': ('unboundLocal', 0, 1, '''
        def f():
            a.append(absent)
            a = []
        f()
    '''),
    'missing_argument_preserves_previous_write': ('nameError "absent"', 1, 1, '''
        def f():
            global x, marker
            x = []
            marker = x
            x.append(2)
            try:
                x.append(absent)
            finally:
                x.append(3)
        f()
    '''),
    'captured_alias': (None, 1, 1, '''
        def f():
            global x
            a = []
            def g():
                a.append(7)
            g()
            x = a
        f()
    '''),
    'receiver_attribute_precedes_argument': ('attributeError', 0, 1, '''
        def f():
            x = 4
            x.append(absent)
        f()
    '''),
    'iterator_sees_append': (None, 1, 1, '''
        def f():
            global x, marker
            x = []
            it = iter(x)
            x.append(3)
            item = next(it)
            marker = item
        f()
    '''),
    'for_break_preserves_iterator_position': (None, 2, 1, '''
        def f():
            global x, global_x, marker
            x = [1, 2, 3, 4]
            global_x = []
            it = iter(x)
            n = 1
            for item in it:
                if n > 0:
                    global_x.append(item)
                else:
                    break
                n -= 1
            after = next(it)
            marker = after
        f()
    '''),
    'for_reaches_append_after_acquisition': (None, 2, 1, '''
        def f():
            global x, global_x, marker
            x = [1]
            global_x = []
            n = 1
            for item in x:
                global_x.append(item)
                if n > 0:
                    x.append(2)
                n -= 1
            else:
                marker = 7
        f()
    '''),
    'for_exhaustion_stays_terminal': (None, 2, 1, '''
        def f():
            global x, global_x, marker
            x = [1]
            global_x = []
            it = iter(x)
            for item in it:
                global_x.append(item)
            x.append(2)
            for item in it:
                global_x.append(item)
            else:
                marker = 7
        f()
    '''),
    'class_rebind': (None, 1, 1, '''
        class O(object):
            def __init__(self):
                self = ['local']
        o = O()
        assert type(o) != list
        tail = 1
    '''),
    'type_lookup_before_argument': ('nameError "type"', 0, 0, '''
        assert type(absent) != later
    '''),
    'nonliteral_display': ('compiler', 0, 0, '''
        def f(a):
            x = [a]
    '''),
    'nonpositional_append': ('compiler', 0, 0, '''
        def f():
            x = []
            x.append(object=1)
    '''),
}


def main():
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    emit = PEER['PEER']['EMIT']
    snippets, stock = [], {}
    for i, (name, (failure, _, _, raw)) in enumerate(CONTROLS.items()):
        source = textwrap.dedent(raw).strip() + '\n'
        profile = ('stock' if name == 'class_rebind' else 'iterator' if name in
                   {'iterator_sees_append', 'for_break_preserves_iterator_position',
                    'for_exhaustion_stays_terminal'} else 'empty')
        env = {'__builtins__': {}}
        if profile == 'stock':
            env['__builtins__'].update(object=object, type=type, list=list, __build_class__=__build_class__)
            env['__name__'] = '__main__'
        elif profile == 'iterator':
            env['__builtins__'].update(iter=iter, next=next)
        try:
            exec(compile(source, name, 'exec', dont_inherit=True), env)
            assert failure in (None, 'compiler'), name
        except AttributeError as exc:
            assert failure == 'attributeError' and str(exc) == "'int' object has no attribute 'append'"
        except UnboundLocalError as exc:
            assert failure == 'unboundLocal' and "'a'" in str(exc)
        except NameError as exc:
            assert failure == f'nameError "{exc.name}"' and str(exc) == f"name '{exc.name}' is not defined"
        stock[name] = env
        _, mark, module = emit(ast.parse(source), source).partition('public def pythonSource')
        assert mark, name
        snippets.append(f'section\nopen Source\nprivate def p{i}' + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observe "{name}" "{profile}" p{i}\nend\n')
    # The stock descriptors supplied to Seeded must not fill either missing
    # captured binding. A present noncallable builder is validated *after* the
    # base argument lookup; an absent builder instead prevents that lookup.
    source = 'class O(object):\n    def __init__(self):\n        self = []\n'
    _, mark, module = emit(ast.parse(source), source).partition('public def pythonSource')
    assert mark
    for i, (tag, present) in enumerate([('absent_builder', 'false'), ('present_builder', 'true')]):
        snippets.append(f'section\nopen Source\nprivate def captured{i}'
                        + module.replace(' : Module ', ' : Source.Module ', 1)
                        + f'\n#eval observeCapturedBuilder "{tag}" {present} captured{i}\nend\n')
    for builtins, missing in (({}, '__build_class__'), ({'__build_class__': 17}, 'object')):
        try:
            exec(compile(source, '<builder>', 'exec', dont_inherit=True), {'__builtins__': builtins, '__name__': '__main__'})
        except NameError as exc:
            message = '__build_class__ not found' if missing == '__build_class__' else "name 'object' is not defined"
            assert str(exc) == message, exc
        else:
            raise AssertionError('class unexpectedly constructed')
    observed = REPLAY['run_batch'](ROOT, REPLAY['PREAMBLE'] + LEAN, snippets)
    for tag, fault in [('absent_builder', 'missingBuildClass'), ('present_builder', 'nameError "object"')]:
        row = observed[tag]
        assert fault in row['completion'] and row['noAllocation'] and row['noReceipt'], (tag, row)
    for name, (failure, allocations, receipts, _) in CONTROLS.items():
        row = observed[name]
        if failure == 'compiler':
            assert 'compiler' in row, (name, row)
            continue
        assert 'ordinary' in row, (name, row)
        ordinary = row['ordinary']
        assert ordinary == row['finite'] and row['prefix_parity'], (name, row)
        assert ordinary['heap'] == row['heap'] and ordinary['lists'] == row['lists'], (name, row)
        assert ordinary['allocations'] == allocations, (name, row)
        for binding in ('marker', 'tail'):
            if type(stock[name].get(binding)) is int:
                assert ordinary['globals'][binding] == row['globals'][binding] == stock[name][binding], (name, row)
        callee = 'O' if name == 'class_rebind' else 'f'
        assert [receipt[0] for receipt in row['receipts']] == [callee] * receipts, (name, row)
        if failure is None:
            assert ordinary['completion'].endswith('.Completion.normal') and row['seeded'] == 'Except.ok ()', (name, row)
        else:
            assert failure in ordinary['completion'] and failure in row['seeded'], (name, row)
        if name == 'receiver_attribute_precedes_argument':
            # The explicit call entered f, but append attribute lookup failed
            # before the missing argument and before any list allocation.
            assert ordinary['enters'] == [0] and 'attributeError' in row['receipts'][0][1], row
            for result in (ordinary['completion'], row['seeded']):
                payload = result.split('points := [', 1)[1].split(']', 1)[0]
                assert ''.join(chr(int(point)) for point in payload.split(',')) == "'int' object has no attribute 'append'"
        visible = {n: v for n, v in row['lists'].items() if v is not None}
        for key, value in visible.items():
            assert value['items'] == stock[name][key], (name, key, value, stock[name])
            for other, compared in visible.items():
                assert (value['identity'] == compared['identity']) == (stock[name][key] is stock[name][other]), (name, row)
        assert set(visible) == {n for n, v in stock[name].items() if type(v) is list}, (name, row)
    print(f'Linked lists: {len(CONTROLS)} CPython/Ordinary/Finite/Seeded controls and 2 captured builder masks checked')


if __name__ == '__main__':
    main()
