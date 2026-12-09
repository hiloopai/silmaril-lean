module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetSupersetChecks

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
saved = note(1, left).issuperset
"#

def successSource := setup ++ r#"
def touch():
    events.append(3)
    left.add(99)
    left.add(False)
    left.add(21.5)
    right.add(41)
    return ()
before = repr((left.issuperset(right), right.issuperset(left)))
after = repr((saved(note(2, right), *touch(), **note(4, {})), right.issuperset(alias)))
shapes = repr((left.issuperset(alias), left.issuperset(set()), set().issuperset(left), set().issuperset(set())))
partial = repr((set([1, 2]).issuperset(set([1.0, 3])), set([1.0, 3]).issuperset(set([1, 2]))))
keys = repr((set([1, 0, True, None]).issuperset(set([None, 1.0, -0.0, True])), set([1]).issuperset(set([True])), set([1]).issuperset(set([2]))))
unchanged = repr((left, right))
def active(x, y):
    for a in x:
        for b in y:
            return repr((x.issuperset(y), y.issuperset(x)))
active_result = active(left, right)
def boundary():
    full = full_set()
    return repr((full.issuperset(full), full.issuperset(set()), set().issuperset(full), full.issuperset(set([1023.0])), full.issuperset(set([1024]))))
capacity = boundary()
inf = 1e300 * 1e300
nan = inf - inf
nonfinite = repr((set([nan, -inf, inf]).issuperset(set([inf, nan])), set([inf]).issuperset(set([nan]))))
only_method = set([21]).issuperset
"#

def expected : List (String × String) :=
  [("before", "(False, False)"), ("after", "(True, False)"), ("shapes", "(True, True, False, True)"),
   ("partial", "(False, False)"), ("keys", "(True, False, False)"),
   ("unchanged", "(set([1.0, -0.0, None, True, 7, 41, 11.5, 99, False, 21.5]), set([99, 7.0, 0, True, 1, False, 21.5, 41]))"),
   ("active_result", "(True, False)"), ("capacity", "(True, True, False, True, False)"),
   ("nonfinite", "(True, False)")]

def successEffects : List Int := [1,2,3,4]

inductive Failure where
  | receiver | arity (count : Nat) | keyword | argument | integer | listOperand

def Failure.matches (failure : Failure) (error : Lists.Error) : Bool :=
  match failure with
  | .keyword => match error with | .builtinKeyword (.setSuperset _) "key" => true | _ => false
  | .receiver => error == .missingAttribute (.scalar (.int 0)) "issuperset"
  | .arity count => match error with | .builtinArity (.setSuperset _) 1 1 supplied => count == supplied | _ => false
  | .argument => error == .indexRange 0 0
  | .integer => error == .setSupersetOperand (.scalar (.int 3))
  | .listOperand => match error with | .setSupersetOperand (.list _) => true | _ => false

inductive GoExpected where
  | sharedFault (diagnostic : String)
  | widerFault (diagnostic : String)
  | widerSuccess (exportedText : String)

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
     .keyword, initialText, .sharedFault "issuperset: unexpected keyword arguments"⟩,
   ⟨"spread_keyword", "out = saved(note(2, 3), **note(3, {'key': right}))", [1,2,3],
     .keyword, initialText, .sharedFault "issuperset: unexpected keyword arguments"⟩,
   ⟨"receiver", "out = note(2, 0).issuperset(note(3, right))", [1,2], .receiver, initialText,
     .sharedFault "int has no .issuperset field or method"⟩,
   ⟨"argument_fault_before_keyword", "out = saved(note(2, left.pop()), fail(3), key=note(4, right))", [1,2,3],
     .argument, trimmed, .sharedFault "index 0 out of range: empty list"⟩,
   ⟨"zero_after_clear", "out = saved(*note(2, () if left.clear() == None else (right,)))", [1,2],
     .arity 0, "set([])", .sharedFault "issuperset: got 0 arguments, want 1"⟩,
   ⟨"arity_over_type", "out = saved(*note(2, (3, note(3, right))))", [1,3,2], .arity 2, initialText,
     .sharedFault "issuperset: got 2 arguments, want 1"⟩,
   ⟨"noniterable_after_effect", "out = saved(note(2, 3 if left.pop() == 1 else 4))", [1,2],
     .integer, trimmed, .sharedFault "issuperset: for parameter 1: got int, want iterable"⟩,
   ⟨"list_aliases", "out = repr(saved(note(2, [1, 1.0, -0.0])))", [1,2], .listOperand, initialText,
     .widerSuccess "True"⟩,
   ⟨"miss_before_bad", "out = repr(saved(note(2, [1, 88, []])))", [1,2], .listOperand, initialText,
     .widerSuccess "False"⟩,
   ⟨"bad_before_miss", "out = saved(note(2, [1, [], 88]))", [1,2],
     .listOperand, initialText, .widerFault "issuperset: unhashable type: list"⟩,
   ⟨"empty_hashes_first", "out = set().issuperset(note(2, [[]]))", [1,2],
     .listOperand, initialText, .widerFault "issuperset: unhashable type: list"⟩]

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
  return item.failure.matches error && error == publishedFault &&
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
    let some (.builtin (.setSuperset hidden)) := read "only_method" | return false
    let reached := { state with iterators := [left, right, hidden, 91] }
    let call := fun addr operand => Functions.Builtins.invoke (.setSuperset addr) ⟨[operand], []⟩ reached
    let check := fun addr operand flag =>
      match call addr operand with
      | .ok value next => value == .scalar (.bool flag) && next.heap == reached.heap && next.iterators == reached.iterators
      | _ => false
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      read "alias" == some (.set left) && read "saved" == some (.builtin (.setSuperset left)) &&
      reached.heap[hidden]? == some ⟨.set [int 21], true⟩ && check left (.set right) true &&
      check right (.set left) false && check hidden (.set hidden) true &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

-- The pinned profile exposes no isdisjoint selector; the fallback does not alias it.
def absentSource := "out = set().isdisjoint(set())\n"

#guard (Lists.Attribute.resolve "isdisjoint").isNone
#guard match parseUtf8 absentSource.toUTF8 with
  | .error error => error.kind == .unsupported .attribute
  | _ => false

-- Host-only typed faults, operand/receiver priority and the per-input caps.
#guard (Id.run do
  let bad : Lists.Value := .tuple 97
  let check := fun (heap : Heap) operand want =>
    let before : State := { heap, iterators := [0,1,91] }
    match GoSet.supersetAt 0 operand before with
    | .error error reached => error == want && reached.heap == heap && reached.iterators == before.iterators
    | _ => false
  let empty : Cell := ⟨.set [], true⟩
  let tooMany : Cell := ⟨.set (List.replicate 1024 (int 0) ++ [bad]), true⟩
  return check #[] (int 3) (.setSupersetOperand (int 3)) &&
    check #[] (.set 1) (.danglingAddress 1) &&
    check #[⟨.list [], false⟩, empty] (.set 1) (.wrongCellKind 0) &&
    check #[empty, ⟨.list [], false⟩] (.set 1) (.wrongCellKind 1) &&
    check #[⟨.set [.list 97], true⟩, empty] (.set 1) (.unhashableKey (.list 97)) &&
    check #[⟨.set [.list 97], true⟩, ⟨.set [bad], true⟩] (.set 1) (.unhashableKey (.list 97)) &&
    check #[⟨.set [int 0], true⟩, ⟨.set [int 1, bad], true⟩] (.set 1) (.setKeyProfile bad) &&
    check #[tooMany, empty] (.set 1) .setWorkLimit && check #[empty, tooMany] (.set 1) .setWorkLimit &&
    check #[tooMany] (.set 0) .setWorkLimit)

-- Distinct NaN payloads, signed zeros and int/float representatives share
-- scalar codes; testing them leaves the actual stored words unchanged.
#guard (Id.run do
  let a : Lists.Value := .scalar (.float 0x7ff8000000000042)
  let b : Lists.Value := .scalar (.float 0x7ff8000000000001)
  let zero : Lists.Value := .scalar (.float 0x8000000000000000)
  let prior : State := { heap := #[⟨.set [a, zero, int 7], false⟩,
    ⟨.set [b, int 0, .scalar (.float 0x401c000000000000)], false⟩], iterators := [0,1] }
  let .ok (.scalar (.bool true)) final := GoSet.supersetAt 0 (.set 1) prior | return false
  return final.heap == prior.heap && final.iterators == prior.iterators)

end Silmaril.Languages.Starlark.Frontend.Module.SetSupersetChecks
