module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetAddChecks

open Lists
open Modules (globalSlot)

private def enabled : Functions.Lowering.Resolve.Profile := { set := true }

private def setup := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
def fail(tag):
    events.append(tag)
    return [][0]
s = set([3, 1.0, -0.0])
alias = s
other = set([3])
saved = note(1, alias).add
only_method = set([4]).add
"#

private def boundary := r#"
def full():
    values = []
    for i in range(1024):
        values.append(i)
    return set(values)
"#

def successSource := setup ++ boundary ++ r#"
def argument():
    note(2, other).add(8)
    s.add(4)
    return note(3, 4.0)
returned = repr(saved(argument()))
saved(1)
saved(0)
saved(*(True,))
def walk(target):
    for x in target:
        other.add(10)
        if x == 3:
            continue
        break
    return target.add(None)
def early(target):
    for x in target:
        return x
first = early(s)
walk(alias)
saved(9)
ordered = repr(s)
separate = repr(other)
iteration = repr([x for x in alias])
mapping = repr({x: x for x in s if x != None})
text = '%s' % (s,)
maximum = full()
cap_duplicate = repr((maximum.add(1023.0), 1023 in maximum))
same = repr((first, 9 in alias, 8 in s, 8 in other))
"#

def expected : List (String × String) :=
  [("returned", "None"), ("ordered", "set([3, 1.0, -0.0, 4, True, None, 9])"),
   ("separate", "set([3, 8, 10])"), ("iteration", "[3, 1.0, -0.0, 4, True, None, 9]"),
   ("mapping", "{3: 3, 1.0: 1.0, -0.0: -0.0, 4: 4, True: True, 9: 9}"),
   ("text", "set([3, 1.0, -0.0, 4, True, None, 9])"),
   ("cap_duplicate", "(None, True)"), ("same", "(3, True, False, True)")]

def successEffects : List Int := [1,2,3]

structure Fault where
  name : String
  body : String
  effects : List Int
  go : Except String String

def Fault.source (item : Fault) := setup ++ boundary ++ item.body ++ "\nafter = note(99, 0)\n"

def faults : List Fault :=
  [⟨"keyword", "out = saved(note(2, 7), note(3, 8), key=note(4, []))", [1,2,3,4],
      .error "add: unexpected keyword arguments"⟩,
   ⟨"receiver", "out = note(2, []).add(note(3, 7))", [1,2], .error "list has no .add field or method"⟩,
   ⟨"missing", "out = saved()", [1], .error "add: got 0 arguments, want 1"⟩,
   ⟨"extra", "out = note(2, s).add(note(3, 7), note(4, 8))", [1,2,3,4],
      .error "add: got 2 arguments, want 1"⟩,
   ⟨"arg_fault", "out = saved(note(2, s.add(7)), fail(3), k=note(4, 0))", [1,2,3],
      .error "index 0 out of range: empty list"⟩,
   ⟨"unhashable", "out = saved(note(2, []))", [1,2], .error "add: unhashable type: list"⟩,
   ⟨"active_duplicate", r#"
def run():
    for x in s:
        for y in alias:
            return saved(note(2, 1))
out = run()
"#, [1,2], .error "add: cannot insert into hash table during iteration"⟩,
   ⟨"active_bad_key", "out = [saved(note(2, [])) for x in alias]", [1,2],
      .error "add: cannot insert into hash table during iteration"⟩,
   ⟨"active_keyword", "out = {x: saved(key=note(2, [])) for x in alias}", [1,2],
      .error "add: unexpected keyword arguments"⟩,
   ⟨"text_key", "out = saved(note(2, 'text'))\nresult = repr(s)", [1,2],
      .ok "set([3, 1.0, -0.0, \"text\"])"⟩,
   ⟨"capacity", "target = full()\nout = target.add(note(2, 1024))\nresult = repr(1024 in target)", [1,2], .ok "True"⟩]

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
  let .ok (members, false) := GoSet.Runtime.readCell frame.heap address | return false
  let method := Builtin.setAdd address
  let want := match item.name with
    | "keyword" => error == .builtinKeyword method "key"
    | "receiver" => match error with | .missingAttribute (.list _) "add" => true | _ => false
    | "missing" => error == .builtinArity method 1 1 0
    | "extra" => error == .builtinArity method 1 1 2
    | "arg_fault" => error == .indexRange 0 0
    | "unhashable" => match error with | .unhashableKey (.list _) => true | _ => false
    | "active_duplicate" | "active_bad_key" => error == .activeIteration address
    | "active_keyword" => error == .builtinKeyword method "key"
    | "text_key" => error == .setKeyProfile (.string "text")
    | "capacity" => error == .setWorkLimit &&
        match read "target" with
        | .ok (.set target) => frame.heap[target]? == some ⟨.set ((List.range 1024).map fun n => int (Int.ofNat n)), false⟩
        | _ => false
    | _ => false
  let shown := Functions.Builtins.stringRenderIn frame.heap .repr (.set address)
  let suffix := if item.name == "arg_fault" then ", 7])" else "])"
  return want && members.length == (if item.name == "arg_fault" then 4 else 3) &&
    shown.toOption.bind Lists.Value.stringBytes? == some ("set([3, 1.0, -0.0" ++ suffix).toUTF8.data &&
    (read "alias").toOption == some (.set address) && reached.iterators == caller.iterators &&
    eventsMatch frame.heap events false item.effects && (["out", "after"].all fun n => (read n).toOption.isNone)

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) => Id.run do
    let read := fun name => published.exports.lookup name
    let some (.set address) := read "s" | return false
    let some (.builtin (.setAdd only)) := read "only_method" | return false
    let key := int 1
    let method := Builtin.setAdd address
    let check := fun actual want reached =>
      match Functions.Builtins.invoke method actual reached with
      | .error error final => error == want && final.heap == reached.heap && final.iterators == reached.iterators
      | _ => false
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      state.heap[only]? == some ⟨.set [int 4], true⟩ &&
      read "alias" == some (.set address) && read "saved" == some (.builtin method) &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data) &&
      check ⟨[key], []⟩ (.frozen address) state &&
      check ⟨[.list 0], []⟩ (.frozen address) { state with iterators := [address] } &&
      check ⟨[], []⟩ (.builtinArity method 1 1 0) state &&
      check ⟨[], [("key", key)]⟩ (.builtinKeyword method "key") state
  | _ => false

#guard faults.all checkFault

-- A malformed host cell is never rewritten, even after a matching member.
#guard (Id.run do
  let key := int 7
  let check := fun (heap : Heap) (want : Error) =>
    let prior : State := { heap, iterators := [91] }
    match GoSet.addAt 0 key prior with
    | .error fault reached => fault == want && reached.heap == heap && reached.iterators == prior.iterators
    | _ => false
  return check #[] (.danglingAddress 0) && check #[⟨.list [], true⟩] (.wrongCellKind 0) &&
    check #[⟨.set [key, .tuple 0], false⟩] (.setKeyProfile (.tuple 0)) &&
    check #[⟨.set (List.replicate 1024 key ++ [.tuple 0]), false⟩] .setWorkLimit)

end Silmaril.Languages.Starlark.Frontend.Module.SetAddChecks
