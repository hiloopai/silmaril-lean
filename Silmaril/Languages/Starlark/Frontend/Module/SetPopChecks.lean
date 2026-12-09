module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetPopChecks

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
s = set([3, 1.0, 1, -0.0, 0, None, True, 8, 9, 10, 11, 12])
alias = s
other = set([3, 8])
saved = note(1, alias).pop
"#

def successSource := setup ++ r#"
first = repr(note(2, alias).pop(*note(3, ()), **note(4, {})))
representatives = repr((saved(), alias.pop(), saved(), saved()))
def walk(target):
    for x in target:
        other.pop()
        break
    return target.pop()
retired = repr(walk(alias))
separate = repr(other)
before = repr(s)
alias.add(1)
s.add(-0.0)
ordered = repr(s)
iteration = repr([x for x in alias])
mapping = repr({x: x for x in s})
text = '%s' % (s,)
inf = 1e300 * 1e300
nan = inf - inf
special = set([nan, nan, -inf, inf])
nonfinite = repr((special.pop(), nan in special, special.pop(), special.pop(), special))
x = [7, 8]
d = {'a': 7}
other_methods = repr((x.pop(), x, d.pop('a'), d))
only_nonempty = set([4]).pop
only_virgin = set().pop
emptied = set([8])
emptied.pop()
only_emptied = emptied.pop
def boundary():
    values = []
    for i in range(1024):
        values.append(i)
    full = set(values)
    first = full.pop()
    second = full.pop()
    full.add(0)
    return repr((first, second, len([x for x in full]), [x for x in full][-1]))
capacity = boundary()
"#

def expected : List (String × String) :=
  [("first", "3"), ("representatives", "(1.0, -0.0, None, True)"), ("retired", "8"), ("separate", "set([8])"),
   ("before", "set([9, 10, 11, 12])"), ("ordered", "set([9, 10, 11, 12, 1, -0.0])"),
   ("iteration", "[9, 10, 11, 12, 1, -0.0]"), ("mapping", "{9: 9, 10: 10, 11: 11, 12: 12, 1: 1, -0.0: -0.0}"),
   ("text", "set([9, 10, 11, 12, 1, -0.0])"), ("nonfinite", "(nan, False, -inf, +inf, set([]))"),
   ("other_methods", "(8, [7], 7, {})"), ("capacity", "(0, 1, 1023, 0)")]

def successEffects : List Int := [1,2,3,4]

inductive Failure where
  | receiver | arity (count : Nat) | keyword | argument | active | empty

def Failure.goDiagnostic : Failure → String
  | .receiver => "int has no .pop field or method"
  | .arity count => s!"pop: got {count} arguments, want 0"
  | .keyword => "pop: unexpected keyword arguments"
  | .argument => "index 0 out of range: empty list"
  | .active => "pop: cannot delete from hash table during iteration"
  | .empty => "pop: empty set"

private def initialText := "set([3, 1.0, -0.0, None, True, 8, 9, 10, 11, 12])"
private def withoutHead := "set([1.0, -0.0, None, True, 8, 9, 10, 11, 12])"

structure Fault where
  name : String
  body : String
  effects : List Int
  failure : Failure
  reachedText : String

def Fault.source (item : Fault) := setup ++ item.body ++ "\nafter = note(99, 0)\n"

def faults : List Fault :=
  [⟨"keyword_over_arity", "out = saved(note(2, 7), note(3, 8), key=note(4, []))", [1,2,3,4], .keyword, initialText⟩,
   ⟨"keyword_spread_empty", "target = set()\nout = target.pop(**note(2, {'key': []}))", [1,2], .keyword, initialText⟩,
   ⟨"receiver", "out = note(2, 0).pop(note(3, 7))", [1,2], .receiver, initialText⟩,
   ⟨"arity_one_empty", "out = set().pop(*(note(2, 7),))", [1,2], .arity 1, initialText⟩,
   ⟨"arity_two", "out = note(2, s).pop(note(3, 7), note(4, 8))", [1,2,3,4], .arity 2, initialText⟩,
   ⟨"arg_fault", "out = saved(note(2, s.pop()), fail(3), k=note(4, 0))", [1,2,3], .argument, withoutHead⟩,
   ⟨"arity_after_pop", "out = saved(note(2, s.pop()))", [1,2], .arity 1, withoutHead⟩,
   ⟨"empty_virgin", "out = note(2, set()).pop()", [1,2], .empty, initialText⟩,
   ⟨"empty_drained", r#"
def drain():
    for i in range(10):
        note(2 + i, saved())
    return alias.pop()
out = drain()
"#, [1,2,3,4,5,6,7,8,9,10,11], .empty, "set([])"⟩,
   ⟨"empty_after_effect", "out = saved(*note(2, () if alias.clear() == None else (8,)))",
     [1,2], .empty, "set([])"⟩,
   ⟨"nested_active", r#"
def run():
    for x in s:
        for y in alias:
            note(2, y)
            return saved()
out = run()
"#, [1,2], .active, initialText⟩,
   ⟨"active_comprehension", "out = [note(2, alias).pop() for x in s]", [1,2], .active, initialText⟩,
   ⟨"active_keyword", "out = {x: saved(key=note(2, [])) for x in alias}", [1,2], .keyword, initialText⟩,
   ⟨"active_arity", "out = [saved(note(2, x)) for x in alias]", [1,2], .arity 1, initialText⟩]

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
    | .keyword => match error with | .builtinKeyword (.setPop _) "key" => true | _ => false
    | .receiver => error == .missingAttribute (int 0) "pop"
    | .arity count => match error with | .builtinArity (.setPop _) 0 0 supplied => count == supplied | _ => false
    | .argument => error == .indexRange 0 0
    | .active => error == .activeIteration address
    | .empty => error == .setPopEmpty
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
    let some (.builtin (.setPop nonempty)) := read "only_nonempty" | return false
    let some (.builtin (.setPop virgin)) := read "only_virgin" | return false
    let some (.builtin (.setPop emptied)) := read "only_emptied" | return false
    let check := fun target actual want =>
      let reached := { state with iterators := [target, 91] }
      match Functions.Builtins.invoke (.setPop target) actual reached with
      | .error error final => error == want && final.heap == reached.heap && final.iterators == reached.iterators
      | _ => false
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      state.heap[nonempty]? == some ⟨.set [int 4], true⟩ && state.heap[virgin]? == some ⟨.set [], true⟩ &&
      state.heap[emptied]? == some ⟨.set [], true⟩ && read "alias" == some (.set address) &&
      read "saved" == some (.builtin (.setPop address)) &&
      check virgin ⟨[], []⟩ .setPopEmpty && check emptied ⟨[], []⟩ .setPopEmpty &&
      check nonempty ⟨[], []⟩ (.frozen nonempty) &&
      check virgin ⟨[int 0], []⟩ (.builtinArity (.setPop virgin) 0 0 1) &&
      check virgin ⟨[int 0], [("key", int 0)]⟩ (.builtinKeyword (.setPop virgin) "key") &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

-- An oversized or malformed snapshot cannot return a head or commit a tail.
#guard (Id.run do
  let key := int 7
  let check := fun (heap : Heap) iterators want =>
    let prior : State := { heap, iterators }
    match GoSet.popAt 0 prior with
    | .error fault reached => fault == want && reached.heap == heap && reached.iterators == prior.iterators
    | _ => false
  return check #[] [0] (.danglingAddress 0) && check #[⟨.list [], true⟩] [0] (.wrongCellKind 0) &&
    check #[⟨.set [], false⟩] [0, 91] .setPopEmpty &&
    check #[⟨.set [.tuple 0], true⟩] [0] (.frozen 0) && check #[⟨.set [.tuple 0], false⟩] [0] (.activeIteration 0) &&
    check #[⟨.set [key, .tuple 0], false⟩] [91] (.setKeyProfile (.tuple 0)) &&
    check #[⟨.set (List.replicate 1024 key ++ [.tuple 0]), false⟩] [91] .setWorkLimit)

-- Verify the original words, independently of display and key equality.
#guard (Id.run do
  let first : Lists.Value := .scalar (.float 0x7ff8000000000042)
  let second : Lists.Value := .scalar (.float 0x8000000000000000)
  let prior : State := { heap := #[⟨.set [first, second], false⟩] }
  let .ok picked rest := GoSet.popAt 0 prior | return false
  let .ok last empty := GoSet.popAt 0 rest | return false
  return picked == first && last == second && rest.heap[0]? == some ⟨.set [second], false⟩ &&
    empty.heap[0]? == some ⟨.set [], false⟩)

end Silmaril.Languages.Starlark.Frontend.Module.SetPopChecks
