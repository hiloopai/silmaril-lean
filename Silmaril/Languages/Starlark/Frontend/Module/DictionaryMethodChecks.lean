module

public import Silmaril.Languages.Starlark.Lists.Defs
import Silmaril.Languages.Starlark.Frontend.Module.Thms
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
import all Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Modules (globalSlot)
open Lists (Address Attribute State)

public inductive DictMethodFailure where
  | receiver (selector : Attribute)
  | operand
  | unhashable (selector : Attribute)
  | missingPop (key : Int)
  | emptyPopItem
  | updateNone
  | updatePairType (index : Nat) (value : Int)
  | updatePairLength (index supplied : Nat)
  | updateDuplicate (name : String)
  | arity (selector : Attribute) (supplied : Nat)
  | keyword (selector : Attribute)
  | iterating (selector : Attribute)
  deriving DecidableEq

public def dictMutationVerb : Attribute → String
  | .pop | .popitem => "delete from"
  | .setdefault | .update => "insert into"
  | selector => selector.name

public def DictMethodFailure.goMessage : DictMethodFailure → String
  | .receiver selector => s!"list has no .{selector.name} field or method"
  | .operand => "len: value of type int has no len"
  | .unhashable selector => s!"{selector.name}: unhashable type: list"
  | .missingPop _ => "pop: missing key"
  | .emptyPopItem => "popitem: empty dict"
  | .updateNone => "update: got NoneType, want iterable"
  | .updatePairType index _ => s!"update: dictionary update sequence element #{index} is not iterable (int)"
  | .updatePairLength index supplied => s!"update: dictionary update sequence element #{index} has length {supplied}, want 2"
  | .updateDuplicate name => s!"update: duplicate keyword arg: {reprStr name}"
  | .arity selector@(.get) 0 | .arity selector@(.pop) 0 | .arity selector@(.setdefault) 0 =>
    s!"{selector.name}: got 0 arguments, want at least 1"
  | .arity selector@(.get) n | .arity selector@(.pop) n | .arity selector@(.setdefault) n =>
    s!"{selector.name}: got {n} arguments, want at most 2"
  | .arity .update n => s!"update: got {n} arguments, want at most 1"
  | .arity selector n => s!"{selector.name}: got {n} arguments, want 0"
  | .keyword selector => s!"{selector.name}: unexpected keyword arguments"
  | .iterating selector => s!"cannot {dictMutationVerb selector} hash table during iteration"

public structure DictMethodControl where
  name : String
  source : String
  expected : Except DictMethodFailure Int
  entries : List (Int × Int)
  effects : Int

private def rows : List (Int × Int) := [(7,8), (2,3)]
private def setup :=
  "# 雪\ntarget={7:8,2:3}\nalias=target\nevents=[0]\n" ++
    "def note(mark,value):\n  events[0]=events[0]*10+mark\n  return value\n"

public def dictionaryMethodControls : List DictMethodControl := [
  ⟨"dict-get-saved-live-after-default-effects", setup ++
    "def fallback():\n  alias[7]=30\n  return note(3,99)\n" ++
    "def run():\n  current=target\n  saved=note(1,current).get\n  current={7:75}\n" ++
    "  return saved(note(2,7),fallback())*10+current[7]\nout=run()",
    .ok 375, [(7,30),(2,3)], 123⟩,
  ⟨"dict-get-miss-none-and-explicit-default", setup ++
    "miss=target.get(note(1,9))\nvalue=target.get(*[note(2,9),note(3,41)], **{})\n" ++
    "out=value if miss == None else 0", .ok 41, rows, 123⟩,
  ⟨"dict-get-hit-none-evaluates-default", setup ++
    "other={0:None}\nvalue=other.get(0,note(1,99))\nout=7 if value == None else 0",
    .ok 7, rows, 1⟩,
  ⟨"dict-get-miss-keeps-default-alias", setup ++
    "fallback=[8]\nchosen=alias.get(note(1,9),fallback)\nchosen[0]=41\nout=fallback[0]",
    .ok 41, rows, 1⟩,
  ⟨"dict-get-hit-keeps-value-alias", setup ++
    "item=[8]\nother={7:item}\nchosen=other.get(note(1,7),[99])\nchosen[0]=41\nout=item[0]",
    .ok 41, rows, 1⟩,
  ⟨"dict-get-exact-numeric-tuple-key", setup ++
    "other={(9007199254740992,):12,(9007199254740993,):4}\n" ++
    "out=other.get((9007199254740992.0,),99)*10+other.get((9007199254740993,),99)",
    .ok 124, rows, 0⟩,
  ⟨"dict-get-active-iterator-reads", setup ++
    "saved=alias.get\ndef run():\n  for key in target:\n    return saved(note(1,key))\n  return 0\nout=run()",
    .ok 8, rows, 1⟩,
  ⟨"dict-get-key-rejection-after-default", setup ++
    "out=note(1,alias).get(note(2,[]),note(3,40))", .error (.unhashable .get), rows, 123⟩,
  ⟨"dict-get-unhashable-tuple-in-empty-table", setup ++
    "empty={}\nout=empty.get((note(1,[]),),42)", .error (.unhashable .get), rows, 1⟩,
  ⟨"dict-get-operand-error-before-validation", setup ++
    "out=note(1,alias).get(len(note(2,9)),note(3,40))", .error .operand, rows, 12⟩,
  ⟨"dict-get-receiver-error-before-arguments", setup ++
    "out=note(1,[]).get(note(2,7))", .error (.receiver .get), rows, 1⟩,
  ⟨"dict-get-keywords-before-arity-and-hash", setup ++
    "out=alias.get(note(1,[]),note(2,8),note(3,7),x=note(4,9))", .error (.keyword .get), rows, 1234⟩,
  ⟨"dict-get-arity-before-hash", setup ++
    "out=alias.get(note(1,[]),note(2,8),note(3,7))", .error (.arity .get 3), rows, 123⟩,
  ⟨"dict-get-missing-arity", setup ++
    "out=note(1,alias).get()", .error (.arity .get 0), rows, 1⟩,
  ⟨"dict-clear-saved-and-alias-reuse", setup ++
    "def run():\n  current=target\n  saved=note(1,current).clear\n  current={9:2}\n" ++
    "  result=saved()\n  return len(alias)*10+current[9] if result == None else 0\n" ++
    "observed=run()\nalias[12]=41\nout=observed*100+target[12]", .ok 241, [(12,41)], 1⟩,
  ⟨"dict-clear-reached-active-iterator", setup ++
    "def run():\n  for key in target:\n    note(1,alias).clear()\n    break\n  return len(target)\nout=run()",
    .error (.iterating .clear), rows, 1⟩,
  ⟨"dict-clear-arity-before-iterator-guard", setup ++
    "def run():\n  for key in target:\n    note(1,alias).clear(note(2,9))\n    break\n  return 0\nout=run()",
    .error (.arity .clear 1), rows, 12⟩]

private def int (n : Int) : Lists.Value := .scalar (.int n)

private def caller : State :=
  ({ heap := #[⟨.list [int 63], false⟩], iterators := [0] } : State).write (globalSlot "marker") (int 42)

private def failureMatches (address : Address) (expected : DictMethodFailure) (actual : Lists.Error) : Bool :=
  match expected, actual with
  | .receiver selector, .missingAttribute (.list _) name => selector.name == name
  | .operand, .builtinType .len (.scalar (.int 9))
  | .unhashable _, .unhashableKey (.list _)
  | .unhashable _, .unhashableKey (.tuple _) => true
  | .missingPop key, .missingKey (.scalar (.int actual)) => key == actual
  | .emptyPopItem, .emptyDictionary actual => actual == address
  | .updateNone, .builtinType (.dictUpdate actual) (.scalar .none) => actual == address
  | .updatePairType index value, .dictionaryUpdatePairType actual (.scalar (.int observed)) =>
    index == actual && value == observed
  | .updatePairLength index supplied, .dictionaryUpdatePairLength actual count =>
    index == actual && supplied == count
  | .updateDuplicate name, .multipleArgumentValues actual => name == actual
  | .arity selector count, .builtinArity method minimum maximum supplied =>
    let (lo, hi) : Nat × Nat := match selector with
      | .get | .pop | .setdefault => (1,2)
      | .update => (0,1)
      | _ => (0,0)
    some method == selector.bind (.dict address) && minimum == lo && maximum == hi && supplied == count
  | .keyword selector, .builtinKeyword method "x" => some method == selector.bind (.dict address)
  | .iterating _, .activeIteration bound => bound == address
  | _, _ => false

private def runDictControl (source : String) (expected : Except DictMethodFailure Int)
    (entries : List Lists.Entry) (effects : Int) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let result := Modules.initializeModule resolved.program (fun _ => none) resolved.source caller
  let final := match result with | .ok _ state | .error _ state => state
  let frame := { final with slots := (Modules.enter resolved.source caller).slots }
  let value := frame.bindingValue ∘ globalSlot
  let .ok (.dict target) := value "target" | return false
  let .ok (.list events) := value "events" | return false
  let reaches (frozen : Bool) :=
    final.heap[target]? == some ⟨.dict entries, frozen⟩ &&
      final.heap[events]? == some ⟨.list [int effects], frozen⟩
  return (value "alias").toOption == some (.dict target) && final.iterators == caller.iterators &&
    (final.bindingValue (globalSlot "marker")).toOption == some (int 42) &&
    match expected, result with
    | .ok expected, .ok published _ =>
      published.exports.lookup "out" == some (int expected) && reaches true
    | .error expected, .error (.runtime actual) _ =>
      failureMatches target expected actual && (value "out").toOption.isNone && reaches false
    | _, _ => false

private def runControl (control : DictMethodControl) : Bool :=
  runDictControl control.source control.expected
    (control.entries.map fun (k, v) => Lists.Entry.mk (int k) [.scalar (.int k)] (int v))
    control.effects

#guard dictionaryMethodControls.all runControl

public def dictionaryDeepGetSource : String :=
  let key := (List.range 12).foldl (fun key _ => "(" ++ key ++ ",)") "8"
  s!"key={key}\n" ++ "table={key:37}\n" ++ s!"out=table.get({key},99)"

-- Canonical codes can match the deep key even when pinned Go's candidate
-- comparison exhausts its runtime comparison depth.
#guard match runUtf8 dictionaryDeepGetSource.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (int 37)
  | _ => false

public inductive FrozenDictExpected where
  | published (value : Int)
  | frozen (operation : Attribute)
  | rejected (failure : DictMethodFailure)
  deriving DecidableEq

public structure FrozenDictControl where
  name : String
  selector : Attribute
  source : String
  expected : FrozenDictExpected
  allocated : Bool := false

public def dictionaryMethodProducerLabel := "dictionary_methods"

public def FrozenDictControl.producer (control : FrozenDictControl) : String :=
  match control.selector with
  | .get => "def make():\n  table={7:37}\n  table[2]=table\n  return table.get\nsaved=make()"
  | .pop | .popitem | .setdefault | .update =>
    "def make():\n  return {7:37}." ++ control.selector.name ++ "\nsaved=make()"
  | _ => "def make():\n  return {}.clear\nsaved=make()"

private def frozenSetup :=
  "load('dictionary_methods','saved')\nevents=[0]\ndef note(mark,value):\n  events[0]=mark\n  return value\n"

public def frozenDictControls : List FrozenDictControl := [
  ⟨"dict-get-frozen-hit-and-miss", .get, "load('dictionary_methods','saved')\nout=saved(7,99)+saved(8,4)",
    .published 41, false⟩,
  ⟨"dict-get-export-freezes-receiver", .get, frozenSetup ++ "out=saved(note(1,2)).clear()", .frozen .clear, false⟩,
  ⟨"dict-clear-export-freezes-even-empty-receiver", .clear, frozenSetup ++ "out=note(1,saved)()", .frozen .clear, false⟩,
  ⟨"dict-clear-arity-before-frozen-guard", .clear, frozenSetup ++ "out=saved(note(1,[9]))", .rejected (.arity .clear 1), true⟩]

private def frozenReached (control : FrozenDictControl) : Bool := Id.run do
  let entries : Array Loader.TextEntry :=
    #[⟨control.producer.toUTF8, []⟩, ⟨control.source.toUTF8, [(dictionaryMethodProducerLabel, 0)]⟩]
  let .ok prepared := Loader.prepare entries | return false
  let result := prepared.load 1 ⟨caller, []⟩
  let final := match result with | .ok _ state | .error _ state => state
  let some producer := final.cache.lookup 0 | return false
  let some (.builtin saved) := producer.exports.lookup "saved" | return false
  let some address := (Lists.Value.builtin saved).address? | return false
  let rows :=
    let first := Lists.Entry.mk (int 7) [.scalar (.int 7)] (int 37)
    match control.selector with
    | .get => [first, ⟨int 2, [.scalar (.int 2)], .dict address⟩]
    | .pop | .popitem | .setdefault | .update => [first]
    | _ => []
  let observes (published : Bool) :=
    (published || final.runtime.heap.toList.contains ⟨.list [int 1], false⟩) &&
      final.cache.map Prod.fst == (if published then [1,0] else [0])
  return some saved == control.selector.bind (.dict address) &&
    final.runtime.heap[address]? == some ⟨.dict rows, true⟩ &&
    final.runtime.iterators == caller.iterators &&
    final.runtime.heap.toList.contains ⟨.list [int 9], false⟩ == control.allocated &&
    match control.expected, result with
    | .published value, .ok moduleResult _ =>
      observes true && moduleResult.exports.lookup "out" == some (int value)
    | .frozen _, .error (.initialization 1 (.runtime (.frozen actual))) _ =>
      observes false && actual == address
    | .rejected reason, .error (.initialization 1 (.runtime error)) _ =>
      observes false && failureMatches address reason error
    | _, _ => false

#guard frozenDictControls.all frozenReached

private def runtimeError (source : String) : Option Lists.Error := do
  let .ok (.error (.runtime error) _) := runUtf8 source.toUTF8 | none
  return error

#guard ([.get, .clear] : List Attribute).all fun selector =>
  let select := "a={7:8}." ++ selector.name ++ "\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin left) (.builtin right)), some (.unhashableKey (.tuple _)) =>
    left == right && left.name == selector.name
  | _, _ => false

#guard (parseUtf8 "x={}\nx.clear=0".toUTF8).isOk == false &&
  (parseUtf8 "x={}\nx.update=0".toUTF8).isOk == false

end Silmaril.Languages.Starlark.Frontend.Module
