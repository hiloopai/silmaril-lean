module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetRemoveChecks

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
saved = note(1, alias).remove
only_method = set([4]).remove
"#

def successSource := setup ++ r#"
def argument():
    alias.remove(note(2, 3))
    return note(3, 1)
returned = repr(saved(argument()))
zero = repr(saved(*(0,)))
saved(12, **{})
def walk(target):
    for item in target:
        other.remove(8)
        break
    return target.remove(9)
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
empty_case = repr((empty.remove(2.0), empty))
xs = [7, 8, 7]
list_remove = repr((xs.remove(7), xs))
def boundary():
    values = []
    for i in range(1024):
        values.append(i)
    full = set(values)
    hit = full.remove(1023.0)
    removed = 1023 in full
    full.add(1024)
    return repr((hit, removed, 1024 in full))
capacity = boundary()
"#

def expected : List (String × String) :=
  [("returned", "None"), ("zero", "None"), ("after", "set([True, 8, 10, 11])"),
   ("ordered", "set([True, 8, 10, 11, 1, -0.0])"), ("separate", "set([3])"),
   ("iteration", "[True, 8, 10, 11, 1, -0.0]"),
   ("mapping", "{True: True, 8: 8, 10: 10, 11: 11, 1: 1, -0.0: -0.0}"),
   ("text", "set([True, 8, 10, 11, 1, -0.0])"), ("empty_case", "(None, set([]))"),
   ("list_remove", "(None, [8, 7])"), ("capacity", "(None, False, True)")]

def successEffects : List Int := [1,2,3]

inductive Failure where
  | missing | receiver | arity (count : Nat) | keyword | argument | active
  | unhashable | virginUnhashable | textKey | tupleKey
  deriving DecidableEq

/-- Diagnostic pairs in the oracle: Go intentionally omits the candidate key
from every missing-key message. Checked-only refusals have separate labels. -/
def Failure.goDiagnostic : Failure → String
  | .missing | .virginUnhashable | .textKey | .tupleKey => "remove: missing key"
  | .receiver => "dict has no .remove field or method"
  | .arity count => s!"remove: got {count} arguments, want 1"
  | .keyword => "remove: unexpected keyword arguments"
  | .argument => "index 0 out of range: empty list"
  | .active => "remove: cannot delete from hash table during iteration"
  | .unhashable => "remove: unhashable type: list"

def Failure.shared : Failure → Bool
  | .virginUnhashable | .textKey | .tupleKey => false
  | _ => true

structure Fault where
  name : String
  body : String
  effects : List Int
  failure : Failure
  removedHead : Bool := false

def Fault.source (item : Fault) := setup ++ item.body ++ "\nafter = note(99, 0)\n"

def faults : List Fault :=
  [⟨"keyword", "out = saved(note(2, 7), note(3, 8), key=note(4, []))", [1,2,3,4], .keyword, false⟩,
   ⟨"keyword_spread", "out = saved(**note(2, {'key': []}))", [1,2], .keyword, false⟩,
   ⟨"receiver", "out = note(2, {}).remove(note(3, 7))", [1,2], .receiver, false⟩,
   ⟨"arity_zero", "out = saved()", [1], .arity 0, false⟩,
   ⟨"arity_two", "out = note(2, s).remove(note(3, 7), note(4, 8))", [1,2,3,4], .arity 2, false⟩,
   ⟨"arg_fault", "out = saved(note(2, s.remove(3)), fail(3), k=note(4, 0))", [1,2,3], .argument, true⟩,
   ⟨"miss_after_edit", r#"
def argument():
    s.remove(note(2, 3))
    return note(3, 3.0)
out = saved(argument())
"#, [1,2,3], .missing, true⟩,
   ⟨"miss_none", "out = saved(note(2, None))", [1,2], .missing, false⟩,
   ⟨"miss_bool", "out = saved(note(2, False))", [1,2], .missing, false⟩,
   ⟨"miss_int", "out = saved(*(note(2, 18446744073709551616),))", [1,2], .missing, false⟩,
   ⟨"miss_zero", "out = set([]).remove(note(2, -0.0))", [1,2], .missing, false⟩,
   ⟨"miss_nonfinite", "inf = 1e300 * 1e300\nout = saved(note(2, inf - inf))", [1,2], .missing, false⟩,
   ⟨"nonempty_unhashable", "out = saved(note(2, []))", [1,2], .unhashable, false⟩,
   ⟨"drained_unhashable", "target = set()\ntarget.add(1)\ntarget.remove(1)\nout = target.remove(note(2, []))",
      [1,2], .unhashable, false⟩,
   ⟨"virgin_unhashable", "out = set().remove(note(2, []))", [1,2], .virginUnhashable, false⟩,
   ⟨"active_miss", r#"
def run():
    for x in s:
        for y in alias:
            return saved(note(2, 99))
out = run()
"#, [1,2], .active, false⟩,
   ⟨"active_hit", "out = [saved(note(2, 1)) for x in alias]", [1,2], .active, false⟩,
   ⟨"active_bad_key", "out = [saved(note(2, [])) for x in alias]", [1,2], .active, false⟩,
   ⟨"active_keyword", "out = {x: saved(key=note(2, [])) for x in alias}", [1,2], .keyword, false⟩,
   ⟨"text_key", "out = saved(note(2, 'text'))", [1,2], .textKey, false⟩,
   ⟨"tuple_key", "out = saved(note(2, (1,)))", [1,2], .tupleKey, false⟩]

private def int (value : Int) : Lists.Value := .scalar (.int value)
private def eventsMatch (heap : Heap) (value : Lists.Value) (frozen : Bool) (want : List Int) : Bool :=
  match value with
  | .list addr => heap[addr]? == some ⟨.list (want.map int), frozen⟩
  | _ => false

def Fault.reachedText (item : Fault) :=
  "set([" ++ (if item.removedHead then "" else "3, ") ++ "1.0, -0.0, True, 8, 9, 10, 11, 12])"

/-- Observe the actual checked error and reached state before exporting the
paired diagnostic. No fall-back from guard/key faults to missing-key. -/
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
  let method := Builtin.setRemove address
  let want := match item.failure with
    | .missing => error == .setRemoveMissing
    | .keyword => error == .builtinKeyword method "key"
    | .receiver => match error with | .missingAttribute (.dict _) "remove" => true | _ => false
    | .arity count => error == .builtinArity method 1 1 count
    | .argument => error == .indexRange 0 0
    | .unhashable | .virginUnhashable => match error with | .unhashableKey (.list _) => true | _ => false
    | .active => error == .activeIteration address
    | .textKey => error == .setKeyProfile (.string "text")
    | .tupleKey => match error with | .setKeyProfile (.tuple _) => true | _ => false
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
    let some (.builtin (.setRemove only)) := read "only_method" | return false
    let key := int 1
    let method := Builtin.setRemove address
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

-- Oversized/malformed host snapshots cannot turn into a hit or a miss.
#guard (Id.run do
  let key := int 7
  let check := fun (heap : Heap) query want =>
    let prior : State := { heap, iterators := [91] }
    match GoSet.removeAt 0 query prior with
    | .error fault reached => fault == want && reached.heap == heap && reached.iterators == prior.iterators
    | _ => false
  return check #[] key (.danglingAddress 0) && check #[⟨.list [], true⟩] key (.wrongCellKind 0) &&
    check #[⟨.set [key, .tuple 0], false⟩] key (.setKeyProfile (.tuple 0)) &&
    check #[⟨.set (List.replicate 1024 key ++ [.tuple 0]), false⟩] key .setWorkLimit &&
    check #[⟨.set ((List.range 1024).map fun n => int (Int.ofNat n)), false⟩] (int 1024) .setRemoveMissing)

end Silmaril.Languages.Starlark.Frontend.Module.SetRemoveChecks
