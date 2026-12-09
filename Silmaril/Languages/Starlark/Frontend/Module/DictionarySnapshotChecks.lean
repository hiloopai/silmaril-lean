module

public import Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists (Address DictSnapshot State)

public def snapshotControls : List DictMethodControl := [
  ⟨"dict-snapshot-saved-live-receivers", setup ++
    "def run():\n  current=alias\n  keys=note(1,current).keys\n  values=current.values\n  items=current.items\n" ++
    "  current={0:5}\n  alias[7]=31\n  alias[9]=70\n" ++
    "  a=list(keys())\n  b=list(values())\n  p=list(items())\n" ++
    "  return a[0]*100+b[0]*10+p[2][0]+current[0]\nout=run()",
    .ok 1024, [(7,31),(2,3),(9,70)], 1⟩,
  ⟨"dict-snapshot-order-after-replace-insert-clear", setup ++
    "keys=list(alias.keys())\nvalues=list(alias.values())\nitems=list(alias.items())\n" ++
    "target[7]=31\ntarget[4]=9\ntarget.clear()\ntarget[11]=8\n" ++
    "out=1 if keys==[7,2] and values==[8,3] and items==[(7,8),(2,3)] else 0",
    .ok 1, [(11,8)], 0⟩,
  ⟨"dict-snapshot-shares-child-references", setup ++
    "child=[7]\nother={1:child}\nvalues=list(other.values())\nitems=list(other.items())\n" ++
    "child[0]=41\nother[1]=[]\nvalues[0][0]=42\nout=items[0][1][0]*100+child[0]",
    .ok 4242, rows, 0⟩,
  ⟨"dict-snapshot-active-iterator-reads", setup ++
    "def run():\n  for key in target:\n    k=list(note(1,alias).keys())\n" ++
    "    v=list(note(2,alias).values())\n    p=list(note(3,alias).items())\n" ++
    "    return k[1]*100+v[1]*10+p[0][0]\n  return 0\nout=run()",
    .ok 237, rows, 123⟩,
  ⟨"dict-snapshot-empty-spreads", setup ++
    "empty={}\nsaved=empty.items\nout=len(list(note(1,saved)(*note(2,[]), **note(3,{}))))",
    .ok 0, rows, 123⟩,
  ⟨"dict-snapshot-keyword-before-arity", setup ++
    "out=alias.items(note(1,99),note(2,88),x=note(3,77))",
    .error (.keyword (.snapshot .items)), rows, 123⟩,
  ⟨"dict-snapshot-argument-error-before-arity", setup ++
    "out=alias.values(len(note(1,9)),note(2,88))", .error .operand, rows, 1⟩,
  ⟨"dict-snapshot-invalid-receiver-before-arguments", setup ++
    "out=note(1,[]).keys(note(2,99))", .error (.receiver (.snapshot .keys)), rows, 1⟩] ++
  ([.keys, .values, .items] : List DictSnapshot).map fun kind =>
    ⟨s!"dict-snapshot-{kind.name}-arity-after-effects", setup ++
      s!"out=note(1,alias).{kind.name}(note(2,99))", .error (.arity (.snapshot kind) 1), rows, 12⟩

#guard snapshotControls.all runControl

public def snapshotViewSource :=
  "target={7:8,2:3}\nkeys=target.keys()\nvalues=target.values()\nitems=target.items()\n" ++
    "target[7]=99\ntarget[11]=13\nout=len(keys)*100+len(values)*10+len(items)"

#guard match runUtf8 snapshotViewSource.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int 222)
  | _ => false

public def snapshotProducerLabel := "snapshot_methods"
public def snapshotProducer (kind : DictSnapshot) :=
  "def make():\n  return {7:8,2:3}." ++ kind.name ++ "\nsaved=make()"
public def snapshotFrozenSource :=
  "load('snapshot_methods','saved')\ndef run():\n  snap=saved()\n  snap.append(99)\n  return len(snap)\nout=run()"

private def snapshotFrozen (kind : DictSnapshot) : Bool := Id.run do
  let entries : Array Loader.TextEntry :=
    #[⟨(snapshotProducer kind).toUTF8, []⟩, ⟨snapshotFrozenSource.toUTF8, [(snapshotProducerLabel, 0)]⟩]
  let .ok prepared := Loader.prepare entries | return false
  let .ok published final := prepared.load 1 ⟨caller, []⟩ | return false
  let some producer := final.cache.lookup 0 | return false
  let some (.builtin (.dictSnapshot actual address)) := producer.exports.lookup "saved" | return false
  let entries := rows.map fun (k, v) => Lists.Entry.mk (int k) [.scalar (.int k)] (int v)
  return kind == actual && final.cache.map Prod.fst == [1,0] &&
    final.runtime.heap[address]? == some ⟨.dict entries, true⟩ &&
    published.exports.lookup "out" == some (int 3) && final.runtime.iterators == caller.iterators

#guard ([.keys, .values, .items] : List DictSnapshot).all snapshotFrozen

public def snapshotSelfProducer :=
  "def make():\n  table={}\n  table[7]=table\n  return table.items\nsaved=make()"
public def snapshotSelfSource :=
  "load('snapshot_methods','saved')\nout=saved()[0][1].clear()"

#guard Id.run do
  let entries : Array Loader.TextEntry :=
    #[⟨snapshotSelfProducer.toUTF8, []⟩, ⟨snapshotSelfSource.toUTF8, [(snapshotProducerLabel, 0)]⟩]
  let .ok prepared := Loader.prepare entries | return false
  let .error (.initialization 1 (.runtime (.frozen address))) final := prepared.load 1 ⟨caller, []⟩
    | return false
  let some (.builtin (.dictSnapshot .items receiver)) :=
    final.cache.lookup 0 >>= fun producer => producer.exports.lookup "saved"
    | return false
  let pair := final.runtime.heap.size - 2
  return receiver == address && final.cache.map Prod.fst == [0] &&
    final.runtime.iterators == caller.iterators &&
    final.runtime.heap[address]? == some ⟨.dict [⟨int 7, [.scalar (.int 7)], .dict address⟩], true⟩ &&
    final.runtime.heap[pair]? == some ⟨.tuple [int 7, .dict address] none, false⟩ &&
    final.runtime.heap.toList.getLast? == some ⟨.list [.tuple pair], false⟩

private def snapshotAllocation (kind : DictSnapshot) : Bool := Id.run do
  let key : Lists.Value := .scalar (.float 0x8000000000000000)
  let records : List Lists.Entry :=
    [⟨key, [.scalar (.int 0)], .list 1⟩, ⟨int 9, [.scalar (.int 9)], int 4⟩]
  let before : State := { heap := #[⟨.dict records, true⟩, ⟨.list [int 17], true⟩], iterators := [0] }
  let .ok (.list address) final := Functions.Builtins.invoke (.dictSnapshot kind 0) ⟨[], []⟩ before
    | return false
  let expected : List Lists.Value := match kind with
    | .keys => [key, int 9]
    | .values => [.list 1, int 4]
    | .items => [.tuple 2, .tuple 3]
  return final.iterators == before.iterators &&
    final.heap[0]? == before.heap[0]? && final.heap[1]? == before.heap[1]? &&
    address == (if kind = .items then 4 else 2) && final.heap.size == address + 1 &&
    final.heap[address]? == some ⟨.list expected, false⟩ &&
    (kind != .items ||
      final.heap[2]? == some ⟨.tuple [key, .list 1] none, false⟩ &&
      final.heap[3]? == some ⟨.tuple [int 9, int 4]
        (some [.openTuple, .scalar (.int 9), .scalar (.int 4), .closeTuple]), false⟩)

#guard ([.keys, .values, .items] : List DictSnapshot).all snapshotAllocation

-- The reached argument allocation is already present when dispatch rejects.
-- Neither that rejection nor a malformed receiver read adds snapshot cells.
#guard
  let before : State := { heap := #[⟨.dict [], false⟩, ⟨.list [int 7], false⟩] }
  match Functions.Builtins.invoke (.dictSnapshot .items 0) ⟨[.list 1], []⟩ before,
      Functions.Builtins.invoke (.dictSnapshot .items 1) ⟨[], []⟩ before with
  | .error (.builtinArity (.dictSnapshot .items 0) 0 0 1) badArity,
      .error (.wrongCellKind 1) badCell => badArity.heap == before.heap && badCell.heap == before.heap
  | _, _ => false

#guard ([.keys, .values, .items] : List DictSnapshot).all fun kind =>
  let select := "a={7:8}." ++ kind.name ++ "\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={a:1}") with
  | some (.comparisonType (.builtin left) (.builtin right)),
      some (.unhashableKey (.builtin rejected)) =>
    left == right && left == rejected && left.name == kind.name
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
