module

public import Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.DictionaryMethodChecks
import Silmaril.Languages.Starlark.Functions.Builtins.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

public structure DictUpdateControl where
  name : String
  source : String
  expected : Except DictMethodFailure Int
  entries : List ((Int ⊕ String) × Int)
  effects : Int

private def num : Int → Int ⊕ String := .inl
private def text : String → Int ⊕ String := .inr
private def originalRows : List ((Int ⊕ String) × Int) := [(num 7, 8), (num 2, 3)]

private def inLoop (expression : String) : String :=
  "def run():\n  for key in target:\n    result=" ++ expression ++
    "\n    break\n  return 41\nout=run()"

public def dictUpdateControls : List DictUpdateControl := [
  ⟨"dict-update-saved-mapping-order", setup ++
    "def run():\n  current=alias\n  saved=note(1,current).update\n  current={0:9}\n" ++
    "  result=saved(note(2,{7.0:31,9:41,8:42}))\n  alias.update(alias)\n" ++
    "  return current[0]+target[7] if result==None and type(list(target.keys())[0])==type(0) else 0\nout=run()",
    .ok 40, [(num 7,31),(num 2,3),(num 9,41),(num 8,42)], 12⟩,
  ⟨"dict-update-spread-before-live-mapping-read", setup ++
    "source={7:19}\ndef extra():\n  source[7]=31\n  source[9]=41\n  return note(3,{'x':42})\n" ++
    "result=note(1,alias).update(*note(2,[source]), **extra())\nout=target[7] if result==None else 0",
    .ok 31, [(num 7,31),(num 2,3),(num 9,41),(text "x",42)], 123⟩,
  ⟨"dict-update-positional-before-keywords", setup ++
    "result=alias.update({'é':17,'x':21}, x=note(1,31), **note(2,{'é':32,'z':33}))\n" ++
    "out=target['é']+target['x']+target['z'] if result==None else 0",
    .ok 96, originalRows ++ [(text "é",32),(text "x",31),(text "z",33)], 12⟩,
  ⟨"dict-update-keyword-only", setup ++
    "result=alias.update(x=note(1,31), y=note(2,41))\nout=target['y'] if result==None else 0",
    .ok 41, originalRows ++ [(text "x",31),(text "y",41)], 12⟩,
  ⟨"dict-update-pairs-stock-iterables", setup ++
    "alias.update(((7,13),[9,14],range(11,13),{4:91,5:92}))\nout=target[4]+target[11]",
    .ok 17, [(num 7,13),(num 2,3),(num 9,14),(num 11,12),(num 4,5)], 0⟩,
  ⟨"dict-update-shares-child", setup ++
    "child=[9]\nother={}\nother.update([(7,child)])\nother[7][0]=41\nout=child[0]",
    .ok 41, originalRows, 0⟩,
  ⟨"dict-update-prefix-before-invalid-pair", setup ++
    "out=note(1,alias).update(note(2,[(7,31),[9,41],42,(8,98)]), x=note(3,19))",
    .error (.updatePairType 2 42), [(num 7,31),(num 2,3),(num 9,41)], 123⟩,
  ⟨"dict-update-prefix-before-bad-length", setup ++
    "out=alias.update(note(1,[(9,41),range(10),(8,98)]), x=note(2,19))",
    .error (.updatePairLength 1 10), originalRows ++ [(num 9,41)], 12⟩,
  ⟨"dict-update-prefix-before-bad-key", setup ++
    "out=alias.update(note(1,[(7,31),[9,41],[[],80],(8,98)]), x=note(2,19))",
    .error (.unhashable .update), [(num 7,31),(num 2,3),(num 9,41)], 12⟩,
  ⟨"dict-update-destination-used-as-pair", setup ++
    "out=alias.update(note(1,[(7,31),target,(8,98)]))",
    .error (.iterating .update), [(num 7,31),(num 2,3)], 1⟩,
  ⟨"dict-update-active-no-writes", setup ++ inLoop "note(1,alias).update(*[[]], **{})",
    .ok 41, originalRows, 1⟩,
  ⟨"dict-update-bad-pair-before-active-guard", setup ++ inLoop "alias.update(note(1,[42]))",
    .error (.updatePairType 0 42), originalRows, 1⟩,
  ⟨"dict-update-active-guard-before-bad-key", setup ++ inLoop "alias.update(note(1,[[[],80]]))",
    .error (.iterating .update), originalRows, 1⟩,
  ⟨"dict-update-active-self-write", setup ++ inLoop "alias.update(note(1,target))",
    .error (.iterating .update), originalRows, 1⟩,
  ⟨"dict-update-none-source", setup ++ "out=alias.update(note(1,None), x=note(2,19))",
    .error .updateNone, originalRows, 12⟩,
  ⟨"dict-update-arity-before-source-or-keywords", setup ++
    "out=alias.update(note(1,None), note(2,[]), x=note(3,19))",
    .error (.arity .update 2), originalRows, 123⟩,
  ⟨"dict-update-duplicate-keywords-after-writes", setup ++
    "out=alias.update({9:41}, x=note(1,18), y=note(2,19), **note(3,{'y':29,'x':28,'z':30}))",
    .error (.updateDuplicate "y"), originalRows ++ [(num 9,41),(text "x",28),(text "y",29),(text "z",30)], 123⟩]

#guard dictUpdateControls.all fun control =>
  let rows := control.entries.map fun (key, value) => match key with
    | .inl n => Lists.Entry.mk (int n) [.scalar (.int n)] (int value)
    | .inr name => Lists.Entry.mk (.string name) [.string name] (int value)
  runDictControl control.source control.expected rows control.effects

public def frozenDictUpdateControls : List FrozenDictControl := [
  ⟨"dict-update-frozen-no-writes", .update,
    "load('dictionary_methods','saved')\n" ++
      "out=41 if saved()==None and saved({})==None and saved([])==None else 0", .published 41, false⟩,
  ⟨"dict-update-frozen-valid-pair-unhashable-key", .update,
    frozenSetup ++ "out=saved(note(1,[[[],80]]))", .frozen .update, false⟩,
  ⟨"dict-update-frozen-bad-pair-before-guard", .update,
    frozenSetup ++ "out=saved(note(1,[42]))", .rejected (.updatePairType 0 42), false⟩]

#guard frozenDictUpdateControls.all frozenReached

-- Check the method's own cleanup before any enclosing caller restoration.
#guard Id.run do
  let old := Lists.Entry.mk (int 7) [.scalar (.int 7)] (int 8)
  let added := Lists.Entry.mk (int 9) [.scalar (.int 9)] (int 41)
  let pair : Lists.Cell := ⟨.list [int 9, int 41], false⟩
  let outer : Lists.Cell := ⟨.list [.list 1, int 42], false⟩
  let before : Lists.State := { heap := #[⟨.dict [old], false⟩, pair, outer], iterators := [1,2,1] }
  let .error (.dictionaryUpdatePairType 1 (.scalar (.int 42))) after :=
    Functions.Builtins.invoke (.dictUpdate 0) ⟨[.list 2], [("x", int 27)]⟩ before | return false
  return after.heap == #[⟨.dict [old, added], false⟩, pair, outer] && after.iterators == before.iterators

#guard
  let before : Lists.State := { heap := #[⟨.dict [], false⟩, ⟨.list [], false⟩], iterators := [1] }
  match Functions.Builtins.invoke (.dictUpdate 0) ⟨[.list 1], [("x", int 27)]⟩ before with
  | .ok (.scalar .none) after =>
    after.heap == #[⟨.dict [⟨.string "x", [.string "x"], int 27⟩], false⟩, ⟨.list [], false⟩] &&
      after.iterators == before.iterators
  | _ => false

#guard
  let select := "a={7:8}.update\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.dictUpdate left)) (.builtin (.dictUpdate right))),
      some (.unhashableKey (.tuple _)) => left == right
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
