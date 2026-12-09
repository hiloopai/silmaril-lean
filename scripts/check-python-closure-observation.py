#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Compare checked closure tuple, cell and class observations with CPython 3.13.5."""
import argparse
import ast
import json
from pathlib import Path
import runpy
import sys
import types

NAMES = ('t0', 't1', 't2', 't3', 'marker', 'after')

LEAN = r'''
private def checkClosureRead (label : String) (source : Source.Module) : IO Unit := do
  let result ← match compile source with
    | .error error => pure (Json.mkObj [("rejected", toJson (reprStr error))])
    | .ok compiled => do
      let (_, state) := Run.runPrefix compiled.table 512 compiled.start
      let .finished reached completion := state | throw (IO.userError "unsettled closure read")
      let error := match completion with
        | .normal => Json.null
        | .raised (.raisedInstance (.message .indexError message)) => toJson ("IndexError", text message)
        | .raised value => runtimeView value
        | other => toJson (reprStr other)
      let names := ["t0", "t1", "t2", "t3", "marker", "after"]
      let values := names.map reached.globals
      let binding := fun value => match value with
        | none => toJson "missing"
        | some .none => Json.null
        | some (.int n) => toJson n
        | some (.closureTuple _) => toJson "tuple"
        | some (.closureCell _) => toJson "cell"
        | some (.stockBuiltin .cellType) => toJson "type:cell"
        | _ => toJson "unexpected"
      let tuples ← (values.filterMap fun | some (.closureTuple id) => some id | _ => none).mapM fun id => do
        let some members := reached.heap.closureCells? id | throw (IO.userError "invalid closure tuple")
        return (id, members)
      let ids := tuples.map Prod.fst
      let cells := tuples.flatMap Prod.snd ++
        (values.filterMap fun | some (.closureCell cell) => some cell | _ => none)
      let shares := fun addresses => toJson (addresses.map (fun address => addresses.map (· == address)))
      let contents := cells.map (fun cell => binding ((reached.heap.lookup cell).join))
      let allocations := (List.range reached.heap.next).countP fun n =>
        match reached.heap.contents n with | some (.closureTupleData _) => true | _ => false
      pure (Json.mkObj [("error", error), ("bindings", toJson (values.map binding)),
        ("tuple_identity", shares ids), ("cell_identity", shares cells), ("contents", toJson contents),
        ("tuple_allocations", toJson allocations)])
  IO.println ("PY_REPLAY " ++ (Json.mkObj [("path", toJson label), ("data", result)]).compress)
'''

FACTORY = '''def factory():
 z = 5
 def inner(): return z
 return inner
'''
MULTI = '''def factory():
 z = 5
 a = 8
 def inner(): return z + a
 return inner
t0 = 17
t0 = factory().__closure__
after = 1
'''
FORWARDED = '''def outer():
 x = 5
 def maker():
  def read(): return x
  return read
 return maker
'''
CASES = {
    'single_capture_and_alias': (FACTORY + '''f = factory()
old = f
t0 = f.__closure__
f = None
t1 = old.__closure__
t2 = t0
''', 1),
    'separate_activations': (FACTORY + '''t0 = factory().__closure__
t1 = factory().__closure__
''', 2),
    'separate_tuples_share_forwarded_cell': (FORWARDED + '''maker = outer()
f = maker()
g = maker()
t0 = f.__closure__
t1 = g.__closure__
t2 = f.__closure__
t3 = maker.__closure__
''', 3),
    'zero_captures': ('''def plain(): return 42
def make(): return plain
t0 = plain.__closure__
t1 = make().__closure__
''', 0),
    'reached_nonlocal_write': ('''def make():
 x = 3
 def read():
  nonlocal x
  x = 9
  return x
 return read
f = make()
t0 = f.__closure__
marker = f()
t1 = f.__closure__
''', 1),
    'called_receiver_once': ('''marker = 0
def make():
 global marker
 marker = marker + 1
 x = 3
 def f(): return x
 return f
t0 = make().__closure__
''', 1),
    'effects_before_bad_attribute': ('''t0 = 17
def make():
 global marker
 marker = 9
 return 2
t0 = make().__closure__
after = 1
''', 0),
    'body_error_before_attribute': ('''t0 = 17
def make():
 global marker
 marker = 9
 return missing
t0 = make().__closure__
after = 1
''', 0),
    'failed_body_retains_tuple_allocation': ('''def make():
 x = 3
 def f(): return x
 return missing
t0 = make().__closure__
after = 1
''', 1),
    'receiver_is_live': (FACTORY + '''f = factory()
t0 = f.__closure__
f = False
t0 = f.__closure__
after = 1
''', 1),
    'missing_receiver': ('t0 = missing.__closure__\nafter = 1\n', 0),
    'missing_callable': ('t0 = missing().__closure__\nafter = 1\n', 0),
    'noncallable': ('bad = 3\nt0 = bad().__closure__\nafter = 1\n', 0),
    'wrong_arity': ('def make(x): return x\nt0 = make().__closure__\nafter = 1\n', 0),
    'none_is_not_a_function': ('f = None\nt0 = f.__closure__\n', 0),
}
UNBOUND = '''def factory():
 def read(): return x
 try:
  assert False
  x = 9
 except: pass
 return read
'''
CASES.update({
    'index_and_class': (FACTORY + '''f = factory()
t0 = f.__closure__
t1 = t0[-1]
t2 = f.__closure__[False]
t3 = f.__closure__[0].__class__
''', 1),
    'unbound_cell_class': (UNBOUND + '''f = factory()
t0 = f.__closure__
t1 = f.__closure__[0]
t2 = f.__closure__[-1].__class__
t3 = factory().__closure__[0]
''', 2),
    'forwarded_identity_across_different_tuples': (FORWARDED + '''maker = outer()
t0 = maker.__closure__
t1 = maker().__closure__[0]
t2 = maker().__closure__[-1]
t3 = maker().__closure__[0].__class__
''', 4),
    'factory_rebinds_index_before_read': ('''marker = 3
key = 1
def make():
 global key, marker
 marker = marker + 1
 key = 0
 x = 5
 def read(): return x
 return read
t0 = make().__closure__[key].__class__
after = 1
''', 1),
    'bad_attribute_blocks_index': ('t0 = 17\ndef make():\n global marker\n marker = 7\n return 3\n'
                                   't0 = make().__closure__[missing].__class__\nafter = 1\n', 0),
    'broken_factory_blocks_attribute_and_index': ('t0 = 17\ndef make():\n global marker\n marker = 7\n'
                                                   ' return absent\nt0 = make().__closure__[missing].__class__\n', 0),
    'none_still_evaluates_index': ('def plain(): return 1\nt0 = 17\nt0 = plain.__closure__[missing].__class__\n', 0),
    'none_not_subscriptable': ('def plain(): return 1\nt0 = 17\nt0 = plain.__closure__[0].__class__\n', 0),
    'same_cell_after_nonlocal_write': ('''def make():
 x = 3
 def read():
  nonlocal x
  x = 19
  return x
 return read
f = make()
t0 = f.__closure__[0]
marker = f()
t1 = f.__closure__[-1]
t2 = f.__closure__[0].__class__
''', 1),
})
for label, key in dict(positive='1', negative='-2', truth='True', none='None', text="'0'", decimal='0.0',
                       large='9223372036854775808', min_signed='-9223372036854775808',
                       small='-9223372036854775809', missing='missing').items():
    CASES[f'singleton_bad_index_{label}'] = (FACTORY + 't0 = 17\n' +
        f't0 = factory().__closure__[{key}].__class__\nafter = 1\n', 1)

REFUSALS = {
    'cell_contents_not_observed': FACTORY + 't0 = factory().__closure__[0].cell_contents\n',
    'closure_slicing_unsupported': FACTORY + 't0 = factory().__closure__[:]\n',
    'index_call_out_of_profile': FACTORY + 'def index(): return 0\nt0 = factory().__closure__[index()].__class__\n',
    'arbitrary_call_arguments': FACTORY + 't0 = factory(marker=1).__closure__\n',
}


def stock(source):
    ns = {}
    try:
        exec(compile(source, '<closure audit>', 'exec'), ns)
        error = None
    except Exception as exc:
        error = [type(exc).__name__, str(exc)]
    values = [ns.get(name, 'missing') for name in NAMES]
    tuples = [t for t in values if type(t) is tuple]
    cells = [cell for t in tuples for cell in t] + [c for c in values if type(c) is types.CellType]
    contents = []
    for cell in cells:
        assert type(cell) is types.CellType
        try:
            contents.append(cell.cell_contents)
        except ValueError:
            contents.append('missing')
    def identity(objects):
        return [[a is b for b in objects] for a in objects]
    def binding(value):
        if type(value) is tuple:
            return 'tuple'
        if type(value) is types.CellType:
            return 'cell'
        if value is types.CellType:
            return 'type:cell'
        return value
    return dict(error=error, bindings=list(map(binding, values)), tuple_identity=identity(tuples),
                cell_identity=identity(cells), contents=contents)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    assert sys.implementation.name == 'cpython' and sys.version_info[:3] == (3, 13, 5)
    repo = Path(__file__).resolve().parents[1]
    emitter = runpy.run_path(str(repo / 'tools/python-source/source_ast.py'))
    replay = runpy.run_path(str(repo / 'scripts/replay-python-legacy.py'))
    common = runpy.run_path(str(repo / 'scripts/check-python-module-class.py'))['LEAN']
    sources = {**{label: source for label, (source, _) in CASES.items()}, **REFUSALS, 'multiple_captures': MULTI}
    snippets = []
    for i, (label, source) in enumerate(sources.items()):
        _, marker, tail = emitter['emit'](ast.parse(source), source).partition('public def pythonSource')
        assert marker
        snippets.append(f'section\nopen Source\nprivate def sample{i}' +
                        tail.replace(' : Module ', ' : Source.Module ', 1) +
                        f'\n#eval checkClosureRead "{label}" sample{i}\nend\n')
    rows = replay['run_batch'](repo, replay['PREAMBLE'] + common + LEAN, snippets)
    references = {label: stock(source) for label, source in sources.items()}
    assert rows.keys() == sources.keys()
    assert references['index_and_class']['bindings'][:4] == ['tuple', 'cell', 'cell', 'type:cell']
    assert references['unbound_cell_class']['contents'] == ['missing'] * 3
    for label, row in rows.items():
        if label in REFUSALS:
            assert 'expressionProfile' in row['rejected'], (label, row)
            continue
        if label == 'multiple_captures':
            assert references[label]['contents'] == [8, 5], references[label]
            assert 'unsupportedClosureReceiver' in row['error'] and row['tuple_allocations'] == 0, row
            assert row['bindings'] == [17, 'missing', 'missing', 'missing', 'missing', 'missing'], row
            continue
        expected = dict(references[label], tuple_allocations=CASES[label][1])
        if label in ('noncallable', 'wrong_arity'):
            # These are pre-existing call error tags without CPython's rendered message.
            assert expected['error'][0] == 'TypeError'
            assert isinstance(row['error'], str)
            tag = 'notCallable' if label == 'noncallable' else 'positionalArity'
            assert tag in row['error'], row
            expected['error'] = row['error']
        assert row == expected, (label, row, expected)
    args.output.write_text(json.dumps(dict(stock=references, lean=rows), indent=2, sort_keys=True) + '\n')
    print(f'passed: {len(rows)} CPython closure observations, reached effects, and refusals')


if __name__ == '__main__':
    main()
