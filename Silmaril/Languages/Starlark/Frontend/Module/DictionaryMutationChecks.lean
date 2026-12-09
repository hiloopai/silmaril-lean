module

public import Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

private def inLoop (expression : String) : String :=
  "def run():\n  for key in target:\n    value=" ++ expression ++
    "\n    break\n  return value\nout=run()"

public def dictMutationControls : List DictMethodControl := [
  ⟨"dict-pop-saved-live-after-default-effects", setup ++
    "def fallback():\n  alias[7]=31\n  return note(3,99)\n" ++
    "def run():\n  current=target\n  saved=note(1,current).pop\n  current={7:75}\n" ++
    "  return saved(note(2,7),fallback())*10+current[7]\nout=run()",
    .ok 385, [(2,3)], 123⟩,
  ⟨"dict-pop-survivor-and-reinsert-order", setup ++
    "alias[9]=40\nremoved=target.pop(note(1,2.0))\nalias[2]=44\nkeys=list(target.keys())\n" ++
    "out=removed if keys==[7,9,2] else 0", .ok 3, [(7,8),(9,40),(2,44)], 1⟩,
  ⟨"dict-pop-shares-removed-child", setup ++
    "child=[7]\nother={0:child}\nitem=other.pop(0,[9])\nitem[0]=41\nout=child[0]+len(other)",
    .ok 41, rows, 0⟩,
  ⟨"dict-pop-miss-keeps-default-reference", setup ++
    "fallback=[8]\nitem=alias.pop(note(1,9),fallback)\nitem[0]=41\nout=fallback[0]",
    .ok 41, rows, 1⟩,
  ⟨"dict-pop-none-hit-and-explicit-none-default", setup ++
    "other={0:None}\none=other.pop(0,note(1,99))\ntwo=other.pop(0,None)\n" ++
    "out=7 if one==None and two==None and len(other)==0 else 0", .ok 7, rows, 1⟩,
  ⟨"dict-pop-missing-without-default", setup ++ "out=alias.pop(note(1,9))",
    .error (.missingPop 9), rows, 1⟩,
  ⟨"dict-pop-unhashable-after-clear", setup ++ "alias.clear()\nout=alias.pop(note(1,[]),note(2,99))",
    .error (.unhashable .pop), [], 12⟩,
  ⟨"dict-pop-active-hit", setup ++ inLoop "alias.pop(note(1,7))", .error (.iterating .pop), rows, 1⟩,
  ⟨"dict-pop-active-miss-with-default", setup ++ inLoop "alias.pop(note(1,9),note(2,41))",
    .error (.iterating .pop), rows, 12⟩,
  ⟨"dict-pop-active-guard-before-bad-key", setup ++ inLoop "alias.pop(note(1,[]),note(2,41))",
    .error (.iterating .pop), rows, 12⟩,
  ⟨"dict-pop-arity-before-active-guard", setup ++ inLoop "alias.pop(note(1,[]),note(2,8),note(3,9))",
    .error (.arity .pop 3), rows, 123⟩,
  ⟨"dict-pop-missing-argument", setup ++ "out=note(1,alias).pop()", .error (.arity .pop 0), rows, 1⟩,
  ⟨"dict-setdefault-saved-inserts-at-end", setup ++
    "def run():\n  current=alias\n  saved=note(1,current).setdefault\n  current={7:75}\n" ++
    "  result=saved(*[note(2,9),note(3,41)], **{})\n" ++
    "  return result+current[7] if list(target.keys())==[7,2,9] else 0\nout=run()",
    .ok 116, [(7,8),(2,3),(9,41)], 123⟩,
  ⟨"dict-setdefault-numeric-alias-hit", setup ++ "out=alias.setdefault(note(1,7.0),note(2,41))",
    .ok 8, rows, 12⟩,
  ⟨"dict-setdefault-reads-insertion-by-default", setup ++
    "def fallback():\n  alias[9]=41\n  return note(2,99)\nout=alias.setdefault(note(1,9),fallback())",
    .ok 41, [(7,8),(2,3),(9,41)], 12⟩,
  ⟨"dict-setdefault-shares-inserted-default", setup ++
    "child=[7]\nother={}\nitem=other.setdefault(0,child)\nitem[0]=41\nout=other[0][0]+child[0]",
    .ok 82, rows, 0⟩,
  ⟨"dict-setdefault-omitted-default-and-none-hit", setup ++
    "other={}\none=other.setdefault(0)\ntwo=other.setdefault(0,note(1,99))\n" ++
    "out=7 if one==None and two==None and len(other)==1 else 0",
    .ok 7, rows, 1⟩,
  ⟨"dict-setdefault-active-hit", setup ++ inLoop "alias.setdefault(note(1,7),note(2,41))",
    .ok 8, rows, 12⟩,
  ⟨"dict-setdefault-active-miss", setup ++ inLoop "alias.setdefault(note(1,9),note(2,41))",
    .error (.iterating .setdefault), rows, 12⟩,
  ⟨"dict-setdefault-active-bad-key-before-guard", setup ++ inLoop "alias.setdefault(note(1,[]),note(2,41))",
    .error (.unhashable .setdefault), rows, 12⟩,
  ⟨"dict-setdefault-keywords-before-arity-and-hash", setup ++
    "out=alias.setdefault(note(1,[]),note(2,8),note(3,9),x=note(4,10))",
    .error (.keyword .setdefault), rows, 1234⟩,
  ⟨"dict-setdefault-operand-error-before-lookup", setup ++ "out=note(1,alias).setdefault(len(note(2,9)),note(3,41))",
    .error .operand, rows, 12⟩]

#guard dictMutationControls.all runControl

public def frozenDictMutationControls : List FrozenDictControl := [
  ⟨"dict-pop-frozen-hit", .pop, frozenSetup ++ "out=saved(note(1,7))", .frozen .pop, false⟩,
  ⟨"dict-pop-frozen-miss-with-default", .pop, frozenSetup ++ "out=saved(9,note(1,[9]))",
    .frozen .pop, true⟩,
  ⟨"dict-pop-frozen-guard-before-bad-key", .pop, frozenSetup ++ "out=saved(note(1,[]),99)",
    .frozen .pop, false⟩,
  ⟨"dict-setdefault-frozen-hit", .setdefault, "load('dictionary_methods','saved')\nout=saved(7,99)",
    .published 37, false⟩,
  ⟨"dict-setdefault-frozen-miss", .setdefault, frozenSetup ++ "out=saved(9,note(1,[9]))",
    .frozen .setdefault, true⟩,
  ⟨"dict-setdefault-frozen-bad-key-before-guard", .setdefault, frozenSetup ++ "out=saved(note(1,[]),99)",
    .rejected (.unhashable .setdefault), false⟩]

#guard frozenDictMutationControls.all frozenReached

public def emptyPopSource := "table={}\nout=table.pop([],42)"
public def deepPopSource := dictionaryDeepGetSource.replace "table.get(" "table.pop("

#guard match runUtf8 deepPopSource.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int 37)
  | _ => false

public def dictPopItemControls : List DictMethodControl := [
  ⟨"dict-popitem-first-insertion-and-replacement", setup ++
    "alias[7.0]=31\nalias[9]=40\npair=alias.popitem()\nalias[7]=44\n" ++
    "out=pair[0]*100+pair[1] if type(pair[0])==type(0) and list(target.keys())==[2,9,7] else 0",
    .ok 731, [(2,3),(9,40),(7,44)], 0⟩,
  ⟨"dict-popitem-saved-receiver-after-rebinding", setup ++
    "def run():\n  current=target\n  saved=note(1,current).popitem\n  current={9:75}\n" ++
    "  alias.pop(7)\n  alias[2]=31\n  pair=saved(*note(2,[]), **note(3,{}))\n" ++
    "  return pair[0]*1000+pair[1]*10+current[9]\nout=run()",
    .ok 2385, [], 123⟩,
  ⟨"dict-popitem-spread-effects-before-selection", setup ++
    "def prepare():\n  alias.pop(7)\n  alias[2]=31\n  return note(2,[])\n" ++
    "pair=note(1,alias).popitem(*prepare())\nout=pair[0]*100+pair[1]",
    .ok 231, [], 12⟩,
  ⟨"dict-popitem-shares-stored-tuple-and-value", setup ++
    "key=(7,)\nchild=[8]\nother={key:child}\nother[(7.0,)]=child\n" ++
    "pair=other.popitem()\npair[1][0]=41\n" ++
    "out=child[0]+len(other) if type(pair[0][0])==type(0) else 0",
    .ok 41, rows, 0⟩,
  ⟨"dict-popitem-empty", setup ++ "alias.clear()\nout=note(1,alias).popitem()",
    .error .emptyPopItem, [], 1⟩,
  ⟨"dict-popitem-active", setup ++ inLoop "note(1,alias).popitem()[1]",
    .error (.iterating .popitem), rows, 1⟩,
  ⟨"dict-popitem-arity-before-active-guard", setup ++ inLoop "note(1,alias).popitem(note(2,[91]))",
    .error (.arity .popitem 1), rows, 12⟩,
  ⟨"dict-popitem-keywords-before-arity-and-empty", setup ++
    "alias.clear()\nout=note(1,alias).popitem(note(2,8),x=note(3,9))",
    .error (.keyword .popitem), [], 123⟩,
  ⟨"dict-popitem-operand-error-before-selection", setup ++
    "out=note(1,alias).popitem(len(note(2,9)),note(3,41))",
    .error .operand, rows, 12⟩]

#guard dictPopItemControls.all runControl

#guard match runUtf8
    (setup ++ "out=note(1,alias).popitem(note(2,[91]))").toUTF8 with
  | .ok (.error (.runtime (.builtinArity (.dictPopItem _) 0 0 1)) reached) =>
    reached.heap.toList.contains ⟨.list [int 91], false⟩ &&
      reached.heap.toList.all (fun cell => match cell.contents with | .tuple _ _ => false | _ => true)
  | _ => false

public def frozenDictPopItemControls : List FrozenDictControl := [
  ⟨"dict-popitem-frozen", .popitem, frozenSetup ++ "out=note(1,saved)()", .frozen .popitem, false⟩,
  ⟨"dict-popitem-arity-before-frozen", .popitem, frozenSetup ++ "out=saved(note(1,[9]))",
    .rejected (.arity .popitem 1), true⟩]

#guard frozenDictPopItemControls.all frozenReached

public def frozenEmptyPopItemProducer := "def make():\n  return {}.popitem\nsaved=make()"
public def frozenEmptyPopItemSource := frozenSetup ++ "out=note(1,saved)()"

#guard Id.run do
  let entries : Array Loader.TextEntry :=
    #[⟨frozenEmptyPopItemProducer.toUTF8, []⟩,
      ⟨frozenEmptyPopItemSource.toUTF8, [(dictionaryMethodProducerLabel, 0)]⟩]
  let .ok prepared := Loader.prepare entries | return false
  let .error (.initialization 1 (.runtime (.emptyDictionary address))) final :=
    prepared.load 1 ⟨caller, []⟩ | return false
  let some (.builtin (.dictPopItem receiver)) :=
    final.cache.lookup 0 >>= fun producer => producer.exports.lookup "saved" | return false
  return address == receiver && final.runtime.heap[address]? == some ⟨.dict [], true⟩ &&
    final.runtime.heap.toList.contains ⟨.list [int 1], false⟩ &&
    final.runtime.iterators == caller.iterators && final.cache.map Prod.fst == [0]

public def deepPopItemSource : String :=
  let key := (List.range 12).foldl (fun key _ => "(" ++ key ++ ",)") "8"
  s!"key={key}\n" ++ "table={key:37}\nout=table.popitem()[1]"

#guard match runUtf8 deepPopItemSource.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int 37)
  | _ => false

-- The stored tuple key and list value retain their exact addresses.
#guard Id.run do
  let code : Lists.Key := [.openTuple, .scalar (.int 7), .closeTuple]
  let survivor := Lists.Entry.mk (int 9) [.scalar (.int 9)] (int 4)
  let storedKey : Lists.Cell := ⟨.tuple [int 7] (some code), false⟩
  let child : Lists.Cell := ⟨.list [int 91], false⟩
  let before : Lists.State :=
    { heap := #[⟨.dict [⟨.tuple 1, code, .list 2⟩, survivor], false⟩, storedKey, child],
      iterators := [2] }
  let .ok (.tuple 3) after := Functions.Builtins.invoke (.dictPopItem 0) ⟨[], []⟩ before | return false
  return after.heap == #[⟨.dict [survivor], false⟩, storedKey, child,
    ⟨.tuple [.tuple 1, .list 2] none, false⟩] && after.iterators == before.iterators

-- A guard rejection, including frozen plus active, leaves every heap cell in place.
#guard ([([], true, [0], .emptyDictionary 0), ([], false, [0], .emptyDictionary 0),
    ([⟨int 7, [.scalar (.int 7)], int 8⟩], true, [0], .frozen 0),
    ([⟨int 7, [.scalar (.int 7)], int 8⟩], false, [0], .activeIteration 0)] :
    List (List Lists.Entry × Bool × List Lists.Address × Lists.Error)).all
    fun (rows, frozen, iterators, expected) =>
      let before : Lists.State := { heap := #[⟨.dict rows, frozen⟩], iterators }
      match Functions.Builtins.invoke (.dictPopItem 0) ⟨[], []⟩ before with
      | .error error after => decide (error = expected) && after.heap == before.heap &&
          after.iterators == before.iterators
      | _ => false

-- Go skips hashing on deletion from a never-initialized table. The
-- canonical dictionary has ordered rows and validates every reached key.
#guard match runtimeError emptyPopSource with
  | some (.unhashableKey (.list _)) => true
  | _ => false

#guard ([.pop, .popitem, .setdefault] : List Lists.Attribute).all fun selector =>
  let select := "a={7:8}." ++ selector.name ++ "\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin left) (.builtin right)), some (.unhashableKey (.tuple _)) =>
    left == right && left.name == selector.name
  | _, _ => false

#guard (parseUtf8 "table={}\ntable.setdefault=0".toUTF8).isOk == false

end Silmaril.Languages.Starlark.Frontend.Module
