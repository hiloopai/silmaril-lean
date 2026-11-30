module

public import Silmaril.Languages.Starlark.Frontend.Module.Checks
import all Silmaril.Languages.Starlark.Frontend.Module.Checks
import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Modules (globalSlot)
open Lists (State)

public inductive StoreResult where
  | published (value : Int)
  | operandFailure | invalidReceiver | indexType | unhashableKey
  | bounds (index : Int) (length : Nat)
  | missingKey (key : String)
  | additionFailure (previous : Int)
  | guarded (frozen : Bool)
  | guardedValue (frozen : Bool)

public inductive StoreTarget where
  | list (values : List Int)
  | dict (entries : List (String × Int))
  | listValue (values : List (Int ⊕ String))
  | dictValue (key : String) (values : List (Int ⊕ String))

public structure StoreControl where
  name : String
  source : String
  expected : StoreResult
  target : StoreTarget
  events : List Int
  released : Bool := false

private def note :=
  "events=[0]\ndef note(mark,value):\n  events[0]=events[0],mark\n  return value\n"
private def listTarget := "[7,8]"
private def dictTarget := "{'b':7,'a':8}"
private def listContents : StoreTarget := .list [7,8]
private def dictContents : StoreTarget := .dict [("b",7),("a",8)]

private def setup (target : String) : String := note ++ "target=" ++ target ++ "\nalias=target\n"
private def runStore (stmt : String) : String :=
  "def store():\n  " ++ stmt ++ "\n  return len(target)\nout=store()"
private def lastValue := "\n  for item in target:\n    last=item\n  return last\nout=store()"
private def operands := "note(2,alias)[note(3,1)] = note(1,9)"
private def badKey := "note(2,alias)[note(3,[])] = note(1,9)"

public def subscriptControls : List StoreControl := [
  ⟨"subscript-once-and-live-receiver", setup listTarget ++
    "def choose():\n  alias[0]=77\n  return note(3,1)\n" ++
    "def store():\n  note(2,alias)[choose()] = note(1,9)" ++ lastValue,
    .published 9, .list [77,9], [1,2,3], false⟩,
  ⟨"subscript-negative-and-chained", setup listTarget ++
    "def store():\n  if True:\n    ([alias][0][-1]) = 14" ++ lastValue,
    .published 14, .list [7,14], [], false⟩,
  ⟨"subscript-dict-replace-and-insert", setup dictTarget ++
    runStore "alias['b'] = note(1,9); alias[\"c\"] = note(2,10)",
    .published 3, .dict [("b",9),("a",8),("c",10)], [1,2], false⟩,
  ⟨"subscript-rhs-fails-first", setup listTarget ++
    runStore "note(2,alias)[note(3,1)] = len(note(1,9))", .operandFailure, listContents, [1], false⟩,
  ⟨"subscript-receiver-fails-second", setup listTarget ++
    runStore "len(note(2,9))[note(3,1)] = note(1,9)", .operandFailure, listContents, [1,2], false⟩,
  ⟨"subscript-index-fails-third", setup listTarget ++
    runStore "note(2,alias)[len(note(3,9))] = note(1,9)", .operandFailure, listContents, [1,2,3], false⟩,
  ⟨"subscript-invalid-receiver-after-operands", setup listTarget ++
    runStore "note(2,7)[note(3,1)] = note(1,9)", .invalidReceiver, listContents, [1,2,3], false⟩,
  ⟨"subscript-invalid-list-index", setup listTarget ++ runStore badKey, .indexType, listContents, [1,2,3], false⟩,
  ⟨"subscript-negative-bounds", setup listTarget ++
    runStore "note(2,alias)[-3] = note(1,9)", .bounds (-3) 2, listContents, [1,2], false⟩,
  ⟨"subscript-mutable-dict-key-check", setup dictTarget ++ runStore badKey,
    .unhashableKey, dictContents, [1,2,3], false⟩,
  ⟨"subscript-active-list", setup listTarget ++ runStore ("for item in target:\n    " ++ operands),
    .guarded false, listContents, [1,2,3], true⟩,
  ⟨"subscript-active-dict-before-hash", setup dictTarget ++ runStore ("for item in target:\n    " ++ badKey),
    .guarded false, dictContents, [1,2,3], true⟩]

public def frozenStoreLabel := "pkg:frozen-store"
public def frozenStoreSource := "items=" ++ listTarget ++ "\ntable=" ++ dictTarget ++ "\npayload=[7]\nboxed=[payload]"

private def loadedSetup (exported : String) : String :=
  "load('pkg:frozen-store', imported='" ++ exported ++ "')\n" ++ note ++ "target=imported\nalias=target\n"

public def frozenStoreControls : List StoreControl := [
  ⟨"subscript-frozen-list", loadedSetup "items" ++ runStore operands,
    .guarded true, listContents, [1,2,3], false⟩,
  ⟨"subscript-list-bounds-before-freeze", loadedSetup "items" ++
    runStore "note(2,alias)[note(3,9)] = note(1,9)", .bounds 9 2, listContents, [1,2,3], false⟩,
  ⟨"subscript-frozen-dict-before-hash", loadedSetup "table" ++ runStore badKey,
    .guarded true, dictContents, [1,2,3], false⟩]

private def boxedSetup (container : String) : String :=
  note ++ "value=[7]\ntarget=" ++ container ++ "\nalias=target\n"

private def indexedPlus := "note(1,alias)[note(2,0)] += note(3,[9])"

public def addIndexControls : List StoreControl := [
  ⟨"indexed-plus-integer-list", setup listTarget ++
    "def store():\n  note(1,alias)[note(2,1)] += note(3,9)" ++ lastValue,
    .published 17, .list [7,17], [1,2,3], false⟩,
  ⟨"indexed-plus-integer-dict", setup dictTarget ++ runStore "note(1,alias)['b'] += note(3,9)",
    .published 2, .dict [("b",16),("a",8)], [1,3], false⟩,
  ⟨"indexed-plus-saves-old-value-and-negative-index", setup "[7]" ++
    "holder=[target]\ndef grow():\n  alias[0]=101\n  holder[0]+=[77]\n  return note(3,9)\n" ++
    "def store():\n  note(1,alias)[-1] += grow()" ++ lastValue,
    .published 16, .list [101,16], [1,3], false⟩,
  ⟨"indexed-plus-self-extension", boxedSetup "[value]" ++
    "def store():\n  note(1,alias)[note(2,0)] += note(3,value)\n  return len(value)\nout=store()",
    .published 2, .listValue [.inl 7, .inl 7], [1,2,3], false⟩,
  ⟨"indexed-plus-tuple-and-range", boxedSetup "{'b':value}" ++
    "def store():\n  alias['b'] += (8,9)\n  alias['b'] += range(10,12)\n  return len(value)\nout=store()",
    .published 5, .dictValue "b" [.inl 7, .inl 8, .inl 9, .inl 10, .inl 11], [], false⟩,
  ⟨"indexed-plus-dictionary-keys", boxedSetup "[value]" ++
    "def store():\n  alias[0] += {'z':1,'aa':2}\n  return len(value)\nout=store()",
    .published 3, .listValue [.inl 7, .inr "z", .inr "aa"], [], false⟩,
  ⟨"indexed-plus-receiver-fails-first", setup listTarget ++
    runStore "len(note(1,9))[note(2,0)] += note(3,9)", .operandFailure, listContents, [1], false⟩,
  ⟨"indexed-plus-index-fails-second", setup listTarget ++
    runStore "note(1,alias)[len(note(2,9))] += note(3,9)", .operandFailure, listContents, [1,2], false⟩,
  ⟨"indexed-plus-rhs-fails-after-old-read", setup listTarget ++
    "def fail():\n  alias[0]=100\n  return len(note(3,9))\n" ++
    runStore "note(1,alias)[note(2,0)] += fail()", .operandFailure, .list [100,8], [1,2,3], false⟩,
  ⟨"indexed-plus-list-change-survives-active-store", boxedSetup "[value]" ++
    runStore ("for item in target:\n    " ++ indexedPlus),
    .guarded false, .listValue [.inl 7, .inl 9], [1,2,3], true⟩,
  ⟨"indexed-plus-dict-value-change-survives-active-store", boxedSetup "{'b':value}" ++
    runStore "for item in target:\n    note(1,alias)[note(2,item)] += note(3,[9])",
    .guarded false, .dictValue "b" [.inl 7, .inl 9], [1,2,3], true⟩,
  ⟨"indexed-plus-active-list-value-stops-before-store", boxedSetup "[value]" ++
    runStore ("for item in value:\n    " ++ indexedPlus),
    .guardedValue false, .listValue [.inl 7], [1,2,3], true⟩]

public def frozenAddIndexControls : List StoreControl := [
  ⟨"indexed-plus-frozen-integer-write", loadedSetup "items" ++
    runStore "note(1,alias)[note(2,0)] += note(3,9)", .guarded true, listContents, [1,2,3], false⟩,
  ⟨"indexed-plus-operation-before-frozen-write", loadedSetup "items" ++
    runStore "note(1,alias)[note(2,0)] += note(3,True)", .additionFailure 7, listContents, [1,2,3], false⟩,
  ⟨"indexed-plus-bounds-before-rhs", loadedSetup "items" ++
    runStore "note(1,alias)[note(2,9)] += note(3,9)", .bounds 9 2, listContents, [1,2], false⟩,
  ⟨"indexed-plus-missing-key-before-rhs", loadedSetup "table" ++
    runStore "note(1,alias)['absent'] += note(3,9)", .missingKey "absent", dictContents, [1], false⟩,
  ⟨"indexed-plus-frozen-list-value-stops-before-store",
    "load('pkg:frozen-store', imported='boxed', saved='payload')\n" ++ note ++
      "target=imported\nalias=target\nvalue=saved\n" ++ runStore indexedPlus,
    .guardedValue true, .listValue [.inl 7], [1,2,3], false⟩]

private def int (n : Int) : Lists.Value := .scalar (.int n)

-- Each event stores the previous event chain alongside the new marker.
private def trace (state : State) : Nat → Lists.Value → Option (List Int)
  | 0, _ => none
  | _ + 1, .scalar (.int 0) => some []
  | fuel + 1, .tuple address => do
    let some ⟨.tuple [prior, .scalar (.int marker)] _, _⟩ := state.heap[address]? | none
    return (← trace state fuel prior) ++ [marker]
  | _ + 1, _ => none

private def listMatches (state : State) (address : Lists.Address) (values : List Lists.Value) (frozen : Bool) : Bool :=
  state.heap[address]? == some ⟨.list values, frozen⟩

private def dictMatches (state : State) (address : Lists.Address)
    (entries : List (Lists.Value × Lists.Value)) (frozen : Bool) : Bool :=
  match state.heap[address]? with
  | some ⟨.dict actual, locked⟩ =>
    locked == frozen && actual.map (fun entry => (entry.key, entry.value)) == entries
  | _ => false

private def targetMatches (state : State) (target : Lists.Value) (expected : StoreTarget)
    (frozen : Bool) (value : Option Lists.Value) : Bool :=
  match target, expected with
  | .list address, .list values => listMatches state address (values.map int) frozen
  | .dict address, .dict entries =>
    dictMatches state address (entries.map fun (key, value) => (.string key, int value)) frozen
  | .list address, .listValue values =>
    match value with
    | some (.list payload) =>
      listMatches state address [.list payload] frozen &&
        listMatches state payload (values.map (Sum.elim int Lists.Value.string)) frozen
    | _ => false
  | .dict address, .dictValue key values =>
    match value with
    | some (.list payload) =>
      dictMatches state address [(.string key, .list payload)] frozen &&
        listMatches state payload (values.map (Sum.elim int Lists.Value.string)) frozen
    | _ => false
  | _, _ => false

private def errorMatches (target : Lists.Value) (value : Option Lists.Value)
    (result : StoreResult) (actual : Lists.Error) : Bool :=
  match result, actual with
  | .operandFailure, .builtinType .len (.scalar (.int 9)) => true
  | .invalidReceiver, .assignmentTarget | .indexType, .indexType | .unhashableKey, .unhashableKey (.list _) => true
  | .bounds want size, .indexRange actual length => actual == want && length == size
  | .missingKey want, .missingKey (.string actual) => actual == want
  | .additionFailure want, .integerAddType (.scalar (.int old)) (.scalar (.bool true)) => old == want
  | .guarded true, .frozen address | .guarded false, .activeIteration address => target.address? == some address
  | .guardedValue true, .frozen address | .guardedValue false, .activeIteration address =>
    value.bind Lists.Value.address? == some address
  | _, _ => false

private def caller : State :=
  ({ heap := #[⟨.list [int 63], false⟩], iterators := [0] } : State).write (globalSlot "marker") (int 42)

private def reached (control : StoreControl) (source : Modules.Source)
    (outcome : Modules.Result Modules.Published) (initiallyFrozen : Bool) : Bool := Id.run do
  let final := match outcome with
    | .ok _ state | .error _ state => state
  let frame := { final with slots := (Modules.enter source caller).slots }
  let .ok target := frame.bindingValue (globalSlot "target") | return false
  let .ok (.list events) := frame.bindingValue (globalSlot "events") | return false
  let some ⟨.list [history], _⟩ := final.heap[events]? | return false
  let restored := final.iterators == [0] &&
    (final.bindingValue (globalSlot "marker")).toOption == some (int 42)
  let sameAlias := (frame.bindingValue (globalSlot "alias")).toOption == some target
  let payload := (frame.bindingValue (globalSlot "value")).toOption
  let agrees := match control.expected, outcome with
    | .published value, .ok published _ =>
      published.exports.lookup "out" == some (int value) && targetMatches final target control.target true payload
    | expected, .error (.runtime error) _ =>
      errorMatches target payload expected error && targetMatches final target control.target initiallyFrozen payload &&
        (frame.bindingValue (globalSlot "out")).toOption.isNone
    | _, _ => false
  return restored && sameAlias && agrees && trace final (control.events.length + 2) history == some control.events

private def runPlain (control : StoreControl) : Bool := Id.run do
  let .ok parsed := parseUtf8 control.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  return reached control resolved.source
    (Modules.initializeModule resolved.program (fun _ => none) resolved.source caller) false

private def runFrozen (control : StoreControl) : Bool := Id.run do
  let sources : Array Loader.TextEntry :=
    #[⟨frozenStoreSource.toUTF8, []⟩, ⟨control.source.toUTF8, [(frozenStoreLabel, 0)]⟩]
  let .ok prepared := Loader.prepare sources | return false
  let some consumer := prepared.manifest[1]? | return false
  match prepared.load 1 ⟨caller, []⟩ with
  | .error (.initialization 1 error) session =>
    return session.cache.map Prod.fst == [0] && reached control consumer.source (.error error session.runtime) true
  | _ => return false

#guard subscriptControls.all runPlain && frozenStoreControls.all runFrozen
#guard addIndexControls.all runPlain && frozenAddIndexControls.all runFrozen

private def normalizedStore : Bool := Id.run do
  let .ok parsed := parseUtf8 "def f():\n  receive()[key()] = rhs()".toUTF8 | return false
  let [command] := parsed.commands | return false
  match command.command with
  | .define "f" _ (.setIndex (.call (.scalar (.read "receive")) [] [] none none)
      (.call (.scalar (.read "key")) [] [] none none) (.call (.scalar (.read "rhs")) [] [] none none)) =>
    return command.applications.map (fun app => app.span.start.column) == [3, 13, 22]
  | _ => return false

#guard normalizedStore

/-- Boundary controls paired with pinned Go syntax acceptance. -/
public def subscriptAssignmentSyntax : List (String × String × Bool) := [
  ("subscript-module-store-outside-profile", "xs=[1]\nxs[0]=2", true),
  ("subscript-other-augmented-outside-profile", "def f(xs):\n  xs[0]-=2", true),
  ("subscript-module-augmented-outside-profile", "xs=[1]\nxs[0]+=2", true),
  ("subscript-mixed-pattern-outside-profile", "def f(xs):\n  a,xs[0]=(1,2)", true),
  ("subscript-field-outside-profile", "def f(xs):\n  xs.field=2", true),
  ("subscript-slice-target-outside-profile", "def f(xs):\n  xs[:1]=2", true),
  ("subscript-general-read-outside-profile", "def f(xs):\n  return xs[0]", true),
  ("subscript-missing-key-expression", "def f(xs):\n  xs[]=2", false)]

#guard subscriptAssignmentSyntax.all fun (_, source, _) => (frontendDiagnostic source).isSome

end Silmaril.Languages.Starlark.Frontend.Module
