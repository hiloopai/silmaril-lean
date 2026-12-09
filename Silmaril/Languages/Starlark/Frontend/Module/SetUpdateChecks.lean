module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetUpdateChecks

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
def full_set():
    numbers = []
    for x in range(1024):
        numbers.append(x)
    return set(numbers)
left = set([1.0, 1, -0.0, 0, None, True, 7, 41, 11.5])
alias = left
right = set([99, 7.0, 0, True, 1, False, 21.5])
saved = note(1, left).update
"#

def successSource := setup ++ r#"
def touch():
    events.append(3)
    left.add(8)
    right.add(8)
    right.add(10)
    return ()
returned = repr(saved(note(2, right), *touch(), **note(4, {})))
order = repr([x for x in alias])
kept = repr((left, right))
empty = set()
trivial = repr((saved(), saved(empty), empty.update(empty), empty))
def while_active(target, source):
    for x in target:
        return (target.update(), target.update(set()))
    return None
def read_active(target, source):
    for x in source:
        return target.update(source)
    return None
active_target = repr(while_active(left, right))
other = set([3])
active_source = repr((read_active(other, right), other))
def boundary():
    full = full_set()
    xs = (full.update(full_set()), full.update(), full.update(set()))
    full.pop()
    grew = full.update(set([0]))
    items = [x for x in full]
    return repr((xs, grew, len(items), items[0], items[-1], 1024 in full))
capacity = boundary()
inf = 1e300 * 1e300
nan = inf - inf
nonfinite_set = set([nan, -0.0])
nonfinite = repr((nonfinite_set.update(set([inf, nan, 0, -inf])), nonfinite_set))
only_method = set([21]).update
def rebind():
    base = set([6])
    original = base
    rebound = base.update
    base = set([100])
    return repr((rebound(set([7])), original, base))
rebind_result = rebind()
"#

def expected : List (String × String) :=
  [("returned", "None"), ("order", "[1.0, -0.0, None, True, 7, 41, 11.5, 8, 99, False, 21.5, 10]"),
   ("kept", "(set([1.0, -0.0, None, True, 7, 41, 11.5, 8, 99, False, 21.5, 10]), set([99, 7.0, 0, True, 1, False, 21.5, 8, 10]))"),
   ("trivial", "(None, None, None, set([]))"), ("active_target", "(None, None)"),
   ("active_source", "(None, set([3, 99, 7.0, 0, True, 1, False, 21.5, 8, 10]))"),
   ("capacity", "((None, None, None), None, 1024, 1, 0, False)"),
   ("nonfinite", "(None, set([nan, -0.0, +inf, -inf]))"), ("rebind_result", "(None, set([6, 7]), set([100]))")]

def successEffects : List Int := [1,2,3,4]

inductive Failure where
  | receiver | arity | keyword | argument | integer | listOperand | active | capacity

def Failure.matches (failure : Failure) (error : Lists.Error) (receiver : Address) : Bool :=
  match failure with
  | .keyword => match error with | .builtinKeyword (.setUpdate _) "key" => true | _ => false
  | .receiver => error == .missingAttribute (.scalar (.int 0)) "update"
  | .arity => match error with | .builtinArity (.setUpdate _) 0 1 2 => true | _ => false
  | .argument => error == .indexRange 0 0
  | .integer => error == .setUpdateOperand (.scalar (.int 3))
  | .listOperand => match error with | .setUpdateOperand (.list _) => true | _ => false
  | .active => error == .activeIteration receiver
  | .capacity => error == .setWorkLimit

inductive GoExpected where
  | sharedFault (diagnostic : String)
  | widerFault (diagnostic reachedText : String)
  | widerSuccess (exportedText reachedText : String)

private def initialText := "set([1.0, -0.0, None, True, 7, 41, 11.5])"
private def trimmed := "set([-0.0, None, True, 7, 41, 11.5])"

structure Fault where
  name : String
  body : String
  effects : List Int
  failure : Failure
  reachedText : String
  go : GoExpected

def Fault.source (item : Fault) := setup ++ item.body ++ "\nafter = 99\n"

def faults : List Fault :=
  [⟨"keyword_over_arity_and_type", "out = saved(note(2, 3), note(3, []), key=note(4, right))", [1,2,3,4],
     .keyword, initialText, .sharedFault "update: does not accept keyword arguments"⟩,
   ⟨"spread_keyword", "out = saved(note(2, 3), **note(3, {'key': right}))", [1,2,3],
     .keyword, initialText, .sharedFault "update: does not accept keyword arguments"⟩,
   ⟨"receiver", "out = note(2, 0).update(note(3, right))", [1,2], .receiver, initialText,
     .sharedFault "int has no .update field or method"⟩,
   ⟨"argument_fault_before_keyword", "out = saved(note(2, left.pop()), fail(3), key=note(4, right))", [1,2,3],
     .argument, trimmed, .sharedFault "index 0 out of range: empty list"⟩,
   ⟨"noniterable_after_effect", "out = saved(note(2, 3 if left.pop() == 1 else 4))", [1,2],
     .integer, trimmed, .sharedFault "update: argument #1 is not iterable: int"⟩,
   ⟨"self_after_effect", "out = saved(note(2, alias if left.pop() == 1 else right))", [1,2],
     .active, trimmed, .sharedFault "update: cannot insert into hash table during iteration"⟩,
   ⟨"active_duplicate", "def f():\n    for x in left:\n        return saved(note(2, set([1])))\nout = f()", [1,2],
     .active, initialText, .sharedFault "update: cannot insert into hash table during iteration"⟩,
   ⟨"type_before_guard", "def f():\n    for x in left:\n        return saved(note(2, 3))\nout = f()", [1,2],
     .integer, initialText, .sharedFault "update: argument #1 is not iterable: int"⟩,
   ⟨"multiple_late_type", "out = saved(*note(2, (set([88]), note(3, 3))))", [1,3,2], .arity, initialText,
     .widerFault "update: argument #2 is not iterable: int" "set([1.0, -0.0, None, True, 7, 41, 11.5, 88])"⟩,
   ⟨"multiple_late_alias", "out = saved(note(2, set([88])), note(3, alias))", [1,2,3], .arity, initialText,
     .widerFault "update: cannot insert into hash table during iteration" "set([1.0, -0.0, None, True, 7, 41, 11.5, 88])"⟩,
   ⟨"list_partial", "out = saved(note(2, [88, []]))", [1,2], .listOperand, initialText,
     .widerFault "update: unhashable type: list" "set([1.0, -0.0, None, True, 7, 41, 11.5, 88])"⟩,
   ⟨"result_cap", "full = full_set()\nfull.update(note(2, set([1024])))\nout = repr(len([x for x in full]))", [1,2],
     .capacity, initialText, .widerSuccess "1025" initialText⟩]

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
  let .ok (.error (.runtime publishedFault) _) := runUtf8 item.source.toUTF8 enabled | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let read := fun name => frame.bindingValue (globalSlot name)
  let .ok events := read "events" | return false
  let .ok (.set address) := read "left" | return false
  let .ok (.set right) := read "right" | return false
  let render := fun addr => (Functions.Builtins.stringRenderIn frame.heap .repr (.set addr)).toOption.bind Lists.Value.stringBytes?
  return item.failure.matches error address && error == publishedFault &&
    render address == some item.reachedText.toUTF8.data && render right == some "set([99, 7.0, 0, True, 1, False, 21.5])".toUTF8.data &&
    (read "alias").toOption == some (.set address) && reached.iterators == caller.iterators &&
    eventsMatch frame.heap events false item.effects && (["out", "after"].all fun n => (read n).toOption.isNone)

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) => Id.run do
    let read := fun name => published.exports.lookup name
    let some (.set left) := read "left" | return false
    let some (.set right) := read "right" | return false
    let some (.builtin (.setUpdate hidden)) := read "only_method" | return false
    let some (.set empty) := read "empty" | return false
    let reached := { state with iterators := [left, right, hidden, 91] }
    let call := fun addr args => Functions.Builtins.invoke (.setUpdate addr) ⟨args, []⟩ reached
    let noop := fun addr args =>
      match call addr args with
      | .ok (.scalar .none) next => next.heap == reached.heap && next.iterators == reached.iterators
      | _ => false
    let refuses := fun addr args =>
      match call addr args with
      | .error (.frozen a) next => a == addr && next.heap == reached.heap && next.iterators == reached.iterators
      | _ => false
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      read "alias" == some (.set left) && read "saved" == some (.builtin (.setUpdate left)) &&
      reached.heap[hidden]? == some ⟨.set [int 21], true⟩ && noop left [] && noop left [.set empty] &&
      noop empty [.set empty] && refuses left [.set right] && refuses hidden [.set hidden] &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

-- Host-only priority, caps and atomic refusal on the reached frame.
#guard (Id.run do
  let bad : Lists.Value := .tuple 97
  let check := fun (heap : Heap) stack operand want =>
    let before : State := { heap, iterators := stack }
    match GoSet.updateAt 0 (some operand) before with
    | .error error reached => error == want && reached.heap == heap && reached.iterators == before.iterators
    | _ => false
  let cell := fun members frozen => (⟨.set members, frozen⟩ : Cell)
  let room := (List.range 1023).map (int ∘ Int.ofNat)
  let oversized := List.replicate 1024 (int 0) ++ [bad]
  return check #[] [0] (int 3) (.setUpdateOperand (int 3)) &&
    check #[] [0] (.set 1) (.danglingAddress 1) &&
    check #[⟨.list [], false⟩, cell [int 1] false] [] (.set 1) (.wrongCellKind 0) &&
    check #[cell [] true, ⟨.list [], false⟩] [0] (.set 1) (.wrongCellKind 1) &&
    check #[cell [bad] true, cell [bad] false] [0] (.set 1) (.frozen 0) &&
    check #[cell [bad] false, cell [bad] true] [0] (.set 1) (.activeIteration 0) &&
    check #[cell [bad] false] [] (.set 0) (.activeIteration 0) &&
    check #[cell [bad] true] [0] (.set 0) (.frozen 0) &&
    check #[cell [.list 97] false, cell [bad] false] [] (.set 1) (.unhashableKey (.list 97)) &&
    check #[cell [int 0] false, cell [int 1, bad] false] [] (.set 1) (.setKeyProfile bad) &&
    check #[cell oversized false, cell [int 0] false] [] (.set 1) .setWorkLimit &&
    check #[cell [] false, cell oversized false] [] (.set 1) .setWorkLimit &&
    check #[cell room false, cell [int 1023, int 1024] false] [] (.set 1) .setWorkLimit)

-- Keep the original NaN/zero words and append actual missing operand words.
#guard (Id.run do
  let a : Lists.Value := .scalar (.float 0x7ff8000000000042)
  let b : Lists.Value := .scalar (.float 0x7ff8000000000001)
  let zero : Lists.Value := .scalar (.float 0x8000000000000000)
  let added : Lists.Value := .scalar (.float 0x401c000000000000)
  let rhs : Cell := ⟨.set [b, int 0, added], true⟩
  let prior : State := { heap := #[⟨.set [a, zero], false⟩, rhs], iterators := [1,91] }
  let .ok (.scalar .none) final := GoSet.updateAt 0 (some (.set 1)) prior | return false
  let .ok (.scalar .none) again := GoSet.updateAt 0 (some (.set 1)) final | return false
  return final.heap == #[⟨.set [a, zero, added], false⟩, rhs] && final.iterators == prior.iterators &&
    again.heap == final.heap && again.iterators == final.iterators)

end Silmaril.Languages.Starlark.Frontend.Module.SetUpdateChecks
