module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Defs
meta import Silmaril.Languages.Starlark.Functions.Lowering.Denotation.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetIterationChecks

open Lists Lists.Iteration
open Modules (globalSlot fileSlot)

def enabled : Functions.Lowering.Resolve.Profile := { set := true }

private def setup := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
def fail(tag):
    events.append(tag)
    return [][0]
"#

def shadowSource := r#"
set = [3, 1, 2]
def walk(source):
    items = []
    for item in source:
        items.append(item)
    return items
out = repr((walk(set), [item for item in set]))
"#

def shadowExpected := "([3, 1, 2], [3, 1, 2])"

def successSource := setup ++ r#"
make = set
s = make([3, 1.0, 1, -0.0, 0, True, None, 2, 4, 5, 6, 7, 8, 9, 10])
numbers = make((2, 1, 3))
alias = numbers
box = [s]
def make_source():
    events.append(10)
    return box[0]
def walk(source):
    items = []
    for item in source:
        items.append(item)
    return repr(items)
def loops(outer, inner):
    items = []
    for x in outer:
        for y in inner:
            if y == 1:
                continue
            items.append((x, y))
            if x == 2:
                break
        items.append(x)
    for y in outer:
        items.append(y)
    return repr(items)
def early(outer, inner):
    for x in outer:
        for y in inner:
            note(11, y)
            return repr((x, y))
    return 'empty'
def boundary():
    source = []
    for i in range(1024):
        source.append(i)
    count = 0
    first = -1
    last = -1
    for member in make(source):
        if count == 0:
            first = member
        last = member
        count += 1
    return repr((count, first, last))

ordered = walk(make_source())
empty = walk(make())
nested = loops(numbers, alias)
returned = early(numbers, alias)
revisited = walk(alias)
comp = repr([note(30 + x, (x, y)) for x in note(20, numbers)
             for y in note(40 + x, alias) if y != x])
dict_comp = repr({x: x + 10 for x in alias})
limit = boundary()
"#

def expected : List (String × String) :=
  [("ordered", "[3, 1.0, -0.0, True, None, 2, 4, 5, 6, 7, 8, 9, 10]"), ("empty", "[]"),
   ("nested", "[(2, 2), 2, (1, 2), (1, 3), 1, (3, 2), (3, 3), 3, 2, 1, 3]"),
   ("returned", "(2, 2)"), ("revisited", "[2, 1, 3]"),
   ("comp", "[(2, 1), (2, 3), (1, 2), (1, 3), (3, 2), (3, 1)]"),
   ("dict_comp", "{2: 12, 1: 11, 3: 13}"), ("limit", "(1024, 0, 1023)")]

def successEffects : List Int := [10,11,20,42,32,32,41,31,31,43,33,33]

structure Fault where
  name : String
  source : String
  events : List Int
  go : Except String String

private def fault (name body : String) (events : List Int) (go : Except String String) : Fault :=
  ⟨name, setup ++ "s = set([2, 1, 3])\nalias = s\n" ++ body ++ "\nafter = note(99, 0)\n", events, go⟩

def faults : List Fault :=
  [fault "operand" (r#"
def run():
    for x in fail(1):
        note(9, x)
out = run()
"#) [1] (.error "index 0 out of range: empty list"),
   fault "nested_body" (r#"
def run(source, other):
    for x in source:
        note(10 + x, x)
        for y in other:
            note(20 + y, y)
            if y == 1:
                return [][0]
out = run(note(1, s), alias)
"#) [1,12,22,21] (.error "index 0 out of range: empty list"),
   fault "pattern" (r#"
def run(source):
    for x, y in source:
        note(7, x)
out = run(note(1, s))
"#) [1] (.error "got int in sequence assignment"),
   fault "comprehension" "out = [fail(10 + x) if x == 1 else note(10 + x, x) for x in note(1, s)]"
     [1,12,11] (.error "index 0 out of range: empty list"),
   fault "extension_cutoff" "holder = []\nholder.extend(note(1, s))\nout = repr(holder)"
     [1] (.ok "[2, 1, 3]")]

private def int (value : Int) : Lists.Value := .scalar (.int value)
private def eventsMatch (heap : Heap) (value : Lists.Value) (frozen : Bool) (want : List Int) : Bool :=
  match value with
  | .list addr => heap[addr]? == some ⟨.list (want.map int), frozen⟩
  | _ => false

private def checkFault (item : Fault) : Bool := Id.run do
  let .ok parsed := parseUtf8 item.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands (profile := enabled) | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let read := fun name => frame.bindingValue (globalSlot name)
  let .ok events := read "events" | return false
  let .ok (.set address) := read "s" | return false
  let want := if item.name = "pattern" then some (.unpackTarget (int 2))
    else if item.name = "extension_cutoff" then
      match read "holder" with
      | .ok (.list holder) => if frame.heap[holder]? == some ⟨.list [], false⟩
          then some (.builtinType (.listExtend holder) (.set address)) else none
      | _ => none
    else some (.indexRange 0 0)
  return some error == want && reached.iterators == caller.iterators && eventsMatch frame.heap events false item.events &&
    (read "alias").toOption == some (.set address) && frame.heap[address]? == some ⟨.set ([2,1,3].map int), false⟩ &&
    (["out", "after"].all fun name => (read name).toOption.isNone)

/-- Invoke the same exported function after publication freezes its set argument. -/
def frozenObservation : Option ByteArray := do
  let parsed ← (parseUtf8 successSource.toUTF8).toOption
  let resolved ← (Modules.Resolve.resolve parsed.toCommands (profile := enabled)).toOption
  let .ok published state := Modules.initializeModule resolved.program (fun _ => none) resolved.source
    { iterators := [91] } | none
  let function ← published.exports.lookup "walk"
  let target@(.set address) ← published.exports.lookup "s" | none
  let some cell := state.heap[address]? | none
  if !cell.frozen then none else
    match Functions.Lowering.denoteDispatch resolved.program (List.range resolved.program.size) function
      { positional := [target], keywords := [] } state with
    | .ok output final =>
      if final.iterators == state.iterators && final.heap[address]? == some cell then
        output.stringBytes?.map ByteArray.mk else none
    | .error _ _ => none

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard ([{}, enabled] : List Functions.Lowering.Resolve.Profile).all fun profile =>
  match runUtf8 shadowSource.toUTF8 profile with
  | .ok (.ok published _) => published.exports.lookup "out" == some (.string shadowExpected)
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) =>
    (published.exports.lookup "events").any (fun v => eventsMatch state.heap v true successEffects) &&
      expected.all (fun (name, text) => (published.exports.lookup name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard frozenObservation.map ByteArray.data == ((expected.lookup "ordered").map fun text => text.toUTF8.data)
#guard faults.all checkFault

-- Direct loop controls observe the guards *inside* the body and before the
-- call/module wrappers can restore anything. Reentering an alias pushes a
-- second guard on a mutable set, but no guard on a frozen set.
private def nestedGuards (frozen : Bool) : Bool :=
  let state : State := { heap := #[⟨.set [int 7], frozen⟩], iterators := [91] }
  let expected := if frozen then [91] else [0, 0, 91]
  let leaf : Meaning Flow := fun reached =>
    .ok (.returned (.scalar (.bool (reached.iterators == expected)))) reached
  let inner : Meaning Flow := fun reached => denoteForIn (.name (fileSlot "inner")) leaf (.ok (.set 0) reached)
  match denoteForIn (.name (fileSlot "outer")) inner (.ok (.set 0) state) with
  | .ok (.returned (.scalar (.bool true))) final =>
    final.iterators == state.iterators && final.heap == state.heap &&
      (final.bindingValue (fileSlot "outer")).toOption == some (int 7) &&
      (final.bindingValue (fileSlot "inner")).toOption == some (int 7)
  | _ => false

#guard nestedGuards false && nestedGuards true

private def setupFault (heap : Heap) (want : Error) : Bool :=
  let state : State := { heap, iterators := [91] }
  let body : Meaning Flow := fun reached => .ok .breakLoop reached
  match denoteForIn (.name (fileSlot "x")) body (.ok (.set 0) state) with
  | .error error final => error == want && final.heap == state.heap && final.iterators == state.iterators &&
      (final.bindingValue (fileSlot "x")).toOption.isNone
  | _ => false

#guard setupFault #[] (.danglingAddress 0) && setupFault #[⟨.list [], false⟩] (.wrongCellKind 0) &&
  setupFault #[⟨.set [int 1, .tuple 1], false⟩] (.setKeyProfile (.tuple 1)) &&
  setupFault #[⟨.set (List.replicate 1024 (int 1) ++ [.tuple 1]), true⟩] .setWorkLimit

-- A nested body fault restores the existing guard for the same address,
-- preserving the bind and the append reached by that body.
#guard (Id.run do
  let state : State := { heap := #[⟨.set [int 7], false⟩, ⟨.list [], false⟩], iterators := [0, 91] }
  let name := fileSlot "x"
  let body : Meaning Flow := fun reached =>
    if reached.iterators == [0, 0, 91] then
      Outcome.resume (appendAt 1 (int 7) reached) (fun _ => throw (.indexRange 0 0))
    else .error .notIterable reached
  let .error (.indexRange 0 0) final := denoteForIn (.name name) body (.ok (.set 0) state) | return false
  return final.heap == #[⟨.set [int 7], false⟩, ⟨.list [int 7], false⟩] && final.iterators == [0, 91] &&
    (final.bindingValue name).toOption == some (int 7))

end Silmaril.Languages.Starlark.Frontend.Module.SetIterationChecks
