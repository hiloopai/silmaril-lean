module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetDiscardChecks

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
s = set([3, 1.0, -0.0, True, 8, 9, 10, 11, 12])
alias = s
other = set([3, 8])
saved = note(1, alias).discard
only_method = set([4]).discard
"#

def successSource := setup ++ r#"
def argument():
    alias.discard(note(2, 3))
    return note(3, 1)
returned = repr(saved(argument()))
missing = repr(saved(1.0))
zero_hit = repr(saved(*(0,)))
saved(12)
def walk(target):
    for item in target:
        other.discard(8)
        break
    return target.discard(9)
walk(alias)
after = repr(alias)
alias.add(1)
s.add(-0.0)
ordered = repr(s)
separate = repr(other)
iteration = repr([item for item in alias])
mapping = repr({item: item for item in s})
text = '%s' % (s,)
empty = set([2])
empty.discard(2.0)
empty_case = repr((empty.discard(2), empty))
def boundary():
    values = []
    for i in range(1024):
        values.append(i)
    full = set(values)
    miss = full.discard(1024)
    hit = full.discard(1023.0)
    removed = 1023 in full
    full.add(1024)
    return repr((miss, hit, removed, 1024 in full))
capacity = boundary()
"#

def expected : List (String × String) :=
  [("returned", "None"), ("missing", "None"), ("zero_hit", "None"),
   ("after", "set([True, 8, 10, 11])"), ("ordered", "set([True, 8, 10, 11, 1, -0.0])"),
   ("separate", "set([3])"), ("iteration", "[True, 8, 10, 11, 1, -0.0]"),
   ("mapping", "{True: True, 8: 8, 10: 10, 11: 11, 1: 1, -0.0: -0.0}"),
   ("text", "set([True, 8, 10, 11, 1, -0.0])"), ("empty_case", "(None, set([]))"),
   ("capacity", "(None, None, False, True)")]

def successEffects : List Int := [1,2,3]

structure Fault where
  name : String
  body : String
  effects : List Int
  go : Except String String

def Fault.source (item : Fault) := setup ++ item.body ++ "\nafter = note(99, 0)\n"

def faults : List Fault :=
  [⟨"keyword", "out = saved(note(2, 7), note(3, 8), key=note(4, []))", [1,2,3,4],
      .error "discard: unexpected keyword arguments"⟩,
   ⟨"receiver", "out = note(2, []).discard(note(3, 7))", [1,2], .error "list has no .discard field or method"⟩,
   ⟨"missing", "out = saved()", [1], .error "discard: got 0 arguments, want 1"⟩,
   ⟨"extra", "out = note(2, s).discard(note(3, 7), note(4, 8))", [1,2,3,4],
      .error "discard: got 2 arguments, want 1"⟩,
   ⟨"arg_fault", "out = saved(note(2, s.discard(3)), fail(3), k=note(4, 0))", [1,2,3],
      .error "index 0 out of range: empty list"⟩,
   ⟨"empty_unhashable", "out = set().discard(note(2, []))", [1,2], .error "discard: unhashable type: list"⟩,
   ⟨"active_miss", r#"
def run():
    for x in s:
        for y in alias:
            return saved(note(2, 99))
out = run()
"#, [1,2], .error "discard: cannot delete from hash table during iteration"⟩,
   ⟨"active_hit", "out = [saved(note(2, 1)) for x in alias]", [1,2],
      .error "discard: cannot delete from hash table during iteration"⟩,
   ⟨"active_bad_key", "out = [saved(note(2, [])) for x in alias]", [1,2],
      .error "discard: cannot delete from hash table during iteration"⟩,
   ⟨"active_keyword", "out = {x: saved(key=note(2, [])) for x in alias}", [1,2],
      .error "discard: unexpected keyword arguments"⟩,
   ⟨"text_key", "out = saved(note(2, 'text'))\nresult = repr(s)", [1,2],
      .ok "set([3, 1.0, -0.0, True, 8, 9, 10, 11, 12])"⟩,
   ⟨"tuple_key", "out = saved(note(2, (1,)))\nresult = repr(s)", [1,2],
      .ok "set([3, 1.0, -0.0, True, 8, 9, 10, 11, 12])"⟩]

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
  let method := Builtin.setDiscard address
  let want := match item.name with
    | "keyword" => error == .builtinKeyword method "key"
    | "receiver" => match error with | .missingAttribute (.list _) "discard" => true | _ => false
    | "missing" => error == .builtinArity method 1 1 0
    | "extra" => error == .builtinArity method 1 1 2
    | "arg_fault" => error == .indexRange 0 0
    | "empty_unhashable" => match error with | .unhashableKey (.list _) => true | _ => false
    | "active_miss" | "active_hit" | "active_bad_key" => error == .activeIteration address
    | "active_keyword" => error == .builtinKeyword method "key"
    | "text_key" => error == .setKeyProfile (.string "text")
    | "tuple_key" => match error with | .setKeyProfile (.tuple _) => true | _ => false
    | _ => false
  let shown := Functions.Builtins.stringRenderIn frame.heap .repr (.set address)
  let first := if item.name == "arg_fault" then "" else "3, "
  return want && shown.toOption.bind Lists.Value.stringBytes? ==
      some ("set([" ++ first ++ "1.0, -0.0, True, 8, 9, 10, 11, 12])").toUTF8.data &&
    (read "alias").toOption == some (.set address) && reached.iterators == caller.iterators &&
    eventsMatch frame.heap events false item.effects && (["out", "after"].all fun n => (read n).toOption.isNone)

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) => Id.run do
    let read := fun name => published.exports.lookup name
    let some (.set address) := read "s" | return false
    let some (.builtin (.setDiscard only)) := read "only_method" | return false
    let key := int 1
    let method := Builtin.setDiscard address
    let check := fun actual want reached =>
      match Functions.Builtins.invoke method actual reached with
      | .error error final => error == want && final.heap == reached.heap && final.iterators == reached.iterators
      | _ => false
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      state.heap[only]? == some ⟨.set [int 4], true⟩ &&
      read "alias" == some (.set address) && read "saved" == some (.builtin method) &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data) &&
      check ⟨[key], []⟩ (.frozen address) state &&
      check ⟨[int 99], []⟩ (.frozen address) state &&
      check ⟨[.list 0], []⟩ (.frozen address) { state with iterators := [address] } &&
      check ⟨[], []⟩ (.builtinArity method 1 1 0) state &&
      check ⟨[], [("key", key)]⟩ (.builtinKeyword method "key") state
  | _ => false

#guard faults.all checkFault

-- Validate the entire bounded host snapshot even when the first key matches.
#guard (Id.run do
  let key := int 7
  let check := fun (heap : Heap) query want =>
    let prior : State := { heap, iterators := [91] }
    match GoSet.discardAt 0 query prior with
    | .error fault reached => fault == want && reached.heap == heap && reached.iterators == prior.iterators
    | _ => false
  return check #[] key (.danglingAddress 0) && check #[⟨.list [], true⟩] key (.wrongCellKind 0) &&
    check #[⟨.set [key, .tuple 0], false⟩] key (.setKeyProfile (.tuple 0)) &&
    check #[⟨.set (List.replicate 1024 key ++ [.tuple 0]), false⟩] key .setWorkLimit &&
    check #[⟨.set (List.replicate 1024 key ++ [.tuple 0]), false⟩] (.list 0) (.unhashableKey (.list 0)))

end Silmaril.Languages.Starlark.Frontend.Module.SetDiscardChecks
