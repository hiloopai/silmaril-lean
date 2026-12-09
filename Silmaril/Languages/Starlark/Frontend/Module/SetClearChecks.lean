module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetClearChecks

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
saved = note(1, alias).clear
"#

def successSource := setup ++ r#"
cleared = repr(note(2, alias).clear(*note(3, ()), **note(4, {})))
empty = repr((saved(), s, [x for x in alias], 3 in alias))
s.add(-0.0)
alias.add(0)
s.add(1.0)
alias.add(8)
def walk(target):
    items = []
    for x in target:
        items.append(x)
        other.clear()
    return items
ordered = repr(s)
iterated = repr(walk(alias))
separate = repr(other)
mapping = repr({x: x for x in s})
text = '%s' % (s,)
cleared_again = repr((saved(), s))
s.add(99)
last = repr([x for x in alias])
only_nonempty = set([4]).clear
only_virgin = set().clear
emptied = set([8])
emptied.clear()
only_emptied = emptied.clear
xs = [7, 8]
d = {'a': 7}
other_methods = repr((xs.clear(), xs, d.clear(), d))
def boundary():
    values = []
    for i in range(1024):
        values.append(i)
    full = set(values)
    result = full.clear()
    miss = 1023 in full
    full.add(1024)
    return repr((result, miss, [x for x in full]))
capacity = boundary()
"#

def expected : List (String × String) :=
  [("cleared", "None"), ("empty", "(None, set([]), [], False)"),
   ("ordered", "set([-0.0, 1.0, 8])"), ("iterated", "[-0.0, 1.0, 8]"), ("separate", "set([])"),
   ("mapping", "{-0.0: -0.0, 1.0: 1.0, 8: 8}"), ("text", "set([-0.0, 1.0, 8])"),
   ("cleared_again", "(None, set([]))"), ("last", "[99]"), ("other_methods", "(None, [], None, {})"),
   ("capacity", "(None, False, [1024])")]

def successEffects : List Int := [1,2,3,4]

inductive Failure where
  | receiver | arity (count : Nat) | keyword | argument | active | removeMiss | removeListKey (virgin : Bool)

def Failure.goDiagnostic : Failure → String
  | .receiver => "int has no .clear field or method"
  | .arity count => s!"clear: got {count} arguments, want 0"
  | .keyword => "clear: unexpected keyword arguments"
  | .argument => "index 0 out of range: empty list"
  | .active => "clear: cannot clear hash table during iteration"
  | .removeMiss | .removeListKey true => "remove: missing key"
  | .removeListKey false => "remove: unhashable type: list"

def Failure.shared : Failure → Bool
  | .removeListKey true => false
  | _ => true

private def initialText := "set([3, 1.0, -0.0, True, 8, 9, 10, 11, 12])"

structure Fault where
  name : String
  body : String
  effects : List Int
  failure : Failure
  reachedText : String

def Fault.source (item : Fault) := setup ++ item.body ++ "\nafter = note(99, 0)\n"

def faults : List Fault :=
  [⟨"keyword_over_arity", "out = saved(note(2, 7), note(3, 8), key=note(4, []))", [1,2,3,4], .keyword, initialText⟩,
   ⟨"keyword_spread_empty", "target = set()\nout = target.clear(**note(2, {'key': []}))", [1,2], .keyword, initialText⟩,
   ⟨"receiver", "out = note(2, 0).clear(note(3, 7))", [1,2], .receiver, initialText⟩,
   ⟨"arity_one_empty", "out = set().clear(note(2, 7))", [1,2], .arity 1, initialText⟩,
   ⟨"arity_two", "out = note(2, s).clear(note(3, 7), note(4, 8))", [1,2,3,4], .arity 2, initialText⟩,
   ⟨"arg_fault", "out = saved(note(2, s.clear()), fail(3), k=note(4, 0))", [1,2,3], .argument, "set([])"⟩,
   ⟨"arity_after_edit", "out = saved(note(2, s.add(99)))", [1,2], .arity 1,
     "set([3, 1.0, -0.0, True, 8, 9, 10, 11, 12, 99])"⟩,
   ⟨"nested_active", r#"
def run():
    for x in s:
        for y in alias:
            note(2, y)
            return saved()
out = run()
"#, [1,2], .active, initialText⟩,
   ⟨"active_comprehension", "out = [note(2, alias).clear() for x in s]", [1,2], .active, initialText⟩,
   ⟨"active_keyword", "out = {x: saved(key=note(2, [])) for x in alias}", [1,2], .keyword, initialText⟩,
   ⟨"active_arity", "out = [saved(note(2, x)) for x in alias]", [1,2], .arity 1, initialText⟩,
   ⟨"cleared_remove_miss", "saved()\nout = alias.remove(note(2, 3))", [1,2], .removeMiss, "set([])"⟩,
   ⟨"cleared_remove_list", "saved()\nout = alias.remove(note(2, []))", [1,2], .removeListKey false, "set([])"⟩,
   ⟨"virgin_clear_remove_list", "target = set()\ntarget.clear()\nout = target.remove(note(2, []))", [1,2],
     .removeListKey true, initialText⟩]

private def int (value : Int) : Lists.Value := .scalar (.int value)
private def eventsMatch (heap : Heap) (value : Lists.Value) (frozen : Bool) (want : List Int) : Bool :=
  match value with
  | .list addr => heap[addr]? == some ⟨.list (want.map int), frozen⟩
  | _ => false

def checkFault (item : Fault) : Bool := Id.run do
  let .ok parsed := parseUtf8 item.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands (profile := enabled) | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let read := fun name => frame.bindingValue (globalSlot name)
  let .ok events := read "events" | return false
  let .ok (.set address) := read "s" | return false
  let want := match item.failure with
    | .keyword => match error with | .builtinKeyword (.setClear _) "key" => true | _ => false
    | .receiver => error == .missingAttribute (int 0) "clear"
    | .arity count => match error with | .builtinArity (.setClear _) 0 0 supplied => count == supplied | _ => false
    | .argument => error == .indexRange 0 0
    | .active => error == .activeIteration address
    | .removeMiss => error == .setRemoveMissing
    | .removeListKey _ => match error with | .unhashableKey (.list _) => true | _ => false
  let shown := Functions.Builtins.stringRenderIn frame.heap .repr (.set address)
  return want && shown.toOption.bind Lists.Value.stringBytes? == some item.reachedText.toUTF8.data &&
    (read "alias").toOption == some (.set address) && reached.iterators == caller.iterators &&
    eventsMatch frame.heap events false item.effects && (["out", "after"].all fun n => (read n).toOption.isNone)

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) => Id.run do
    let read := fun name => published.exports.lookup name
    let some (.set address) := read "s" | return false
    let some (.builtin (.setClear nonempty)) := read "only_nonempty" | return false
    let some (.builtin (.setClear virgin)) := read "only_virgin" | return false
    let some (.builtin (.setClear emptied)) := read "only_emptied" | return false
    let checkEmpty := fun target =>
      let reached := { state with iterators := [target, 91] }
      match Functions.Builtins.invoke (.setClear target) ⟨[], []⟩ reached with
      | .ok (.scalar .none) final => final.heap == reached.heap && final.iterators == reached.iterators
      | _ => false
    let checkFault := fun target actual want =>
      let reached := { state with iterators := [target, 91] }
      match Functions.Builtins.invoke (.setClear target) actual reached with
      | .error error final => error == want && final.heap == reached.heap && final.iterators == reached.iterators
      | _ => false
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      state.heap[nonempty]? == some ⟨.set [int 4], true⟩ && state.heap[virgin]? == some ⟨.set [], true⟩ &&
      state.heap[emptied]? == some ⟨.set [], true⟩ && read "alias" == some (.set address) &&
      read "saved" == some (.builtin (.setClear address)) && checkEmpty virgin && checkEmpty emptied &&
      checkFault nonempty ⟨[], []⟩ (.frozen nonempty) &&
      checkFault virgin ⟨[int 0], []⟩ (.builtinArity (.setClear virgin) 0 0 1) &&
      checkFault virgin ⟨[int 0], [("key", int 0)]⟩ (.builtinKeyword (.setClear virgin) "key") &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

-- Direct host probes isolate empty-guard bypass from the bounded nonempty edit.
#guard (Id.run do
  let key := int 7
  let check := fun (heap : Heap) iterators want =>
    let prior : State := { heap, iterators }
    match GoSet.clearAt 0 prior with
    | .error fault reached => fault == want && reached.heap == heap && reached.iterators == prior.iterators
    | _ => false
  let emptyActive : State := { heap := #[⟨.set [], false⟩], iterators := [0, 91] }
  let .ok (.scalar .none) untouched := GoSet.clearAt 0 emptyActive | return false
  return untouched.heap == emptyActive.heap && untouched.iterators == emptyActive.iterators &&
    check #[] [0] (.danglingAddress 0) && check #[⟨.list [], true⟩] [0] (.wrongCellKind 0) &&
    check #[⟨.set [.tuple 0], true⟩] [0] (.frozen 0) && check #[⟨.set [.tuple 0], false⟩] [0] (.activeIteration 0) &&
    check #[⟨.set [key, .tuple 0], false⟩] [91] (.setKeyProfile (.tuple 0)) &&
    check #[⟨.set (List.replicate 1024 key ++ [.tuple 0]), false⟩] [91] .setWorkLimit)

end Silmaril.Languages.Starlark.Frontend.Module.SetClearChecks
