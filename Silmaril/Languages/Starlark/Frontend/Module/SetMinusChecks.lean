module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetMinusChecks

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
left = set([1.0, 1, -0.0, 0, None, True, 7, 41, 11.5])
alias = left
right = set([99, 7.0, 0, True, 1, False, 21.5])
"#

def successSource := setup ++ r#"
def touch():
    events.append(2)
    left.add(8)
    left.add(10)
    right.add(8)
    right.add(41)
    return right
merged = note(1, left) - touch()
forward = repr(merged)
reverse = repr(right - left)
self = alias - left
empty_left = set() - right
copy = left - set()
self.add(33)
empty_left.add(31)
copy.add(32)
merged.remove(None)
merged.add(12)
isolation = repr((left, right, self, empty_left, copy, merged))
iteration = repr([x for x in merged])
observed = repr((8 in merged, 10 in merged, 11.5 in merged))
def active(x, y):
    for a in x:
        for b in y:
            result = y - x
            result.add(55)
            return repr(result)
active_result = active(left, right)
def boundary():
    numbers = []
    reversed_numbers = []
    for x in range(1024):
        numbers.append(x)
        reversed_numbers.append(1023 - x)
    asc = set(numbers)
    desc = set(reversed_numbers)
    full = asc - set()
    empty = set() - desc
    erased = asc - desc
    partially = desc - set([1, 1022, 500])
    items = [x for x in full]
    survivors = [x for x in partially]
    return repr((items[0], items[-1], len(items), len([x for x in empty]), len([x for x in erased]), survivors[0], survivors[1], survivors[-1], len(survivors)))
capacity = boundary()
inf = 1e300 * 1e300
nan = inf - inf
nonfinite = repr(set([nan, -inf, inf]) - set([inf, nan]))
numeric = repr((9 - 4, 9.5 - 4))
"#

def expected : List (String × String) :=
  [("forward", "set([None, 11.5, 10])"), ("reverse", "set([99, False, 21.5])"),
   ("isolation", "(set([1.0, -0.0, None, True, 7, 41, 11.5, 8, 10]), set([99, 7.0, 0, True, 1, False, 21.5, 8, 41]), set([33]), set([31]), set([1.0, -0.0, None, True, 7, 41, 11.5, 8, 10, 32]), set([11.5, 10, 12]))"),
   ("iteration", "[11.5, 10, 12]"), ("observed", "(False, True, True)"),
   ("active_result", "set([99, False, 21.5, 55])"),
   ("capacity", "(0, 1023, 1024, 0, 0, 1023, 1021, 0, 1021)"), ("nonfinite", "set([-inf])"), ("numeric", "(5, 5.5)")]

def successEffects : List Int := [1,2]

inductive Failure where
  | type | index

def Failure.matches (failure : Failure) (error : Lists.Error) : Bool :=
  match failure with
  | .type => error == .scalarOperation (.binaryType .sub)
  | .index => error == .indexRange 0 0

inductive GoExpected where
  | sharedFault (diagnostic : String)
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
  [⟨"set_minus_list", "out = note(1, left) - note(2, [7.0])", [1,2], .type, initialText,
     .sharedFault "unknown binary op: set - list"⟩,
   ⟨"list_minus_set", "out = note(1, [7.0]) - note(2, right)", [1,2], .type, initialText,
     .sharedFault "unknown binary op: list - set"⟩,
   ⟨"set_minus_int_after_pop", "out = note(1, left) - note(2, left.pop())", [1,2], .type, trimmed,
     .sharedFault "unknown binary op: set - float"⟩,
   ⟨"int_minus_set", "out = note(1, 3) - note(2, right)", [1,2], .type, initialText,
     .sharedFault "unknown binary op: int - set"⟩,
   ⟨"left_fault_skips_right", "out = fail(1) - note(2, right)", [1], .index, initialText,
     .sharedFault "index 0 out of range: empty list"⟩,
   ⟨"right_fault_beats_type", "out = note(1, []) - fail(2 if left.pop() == 1 else 3)", [1,2], .index, trimmed,
     .sharedFault "index 0 out of range: empty list"⟩]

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

-- Every method in the pinned bound table binds a checked receiver. These
-- suggestions in Go's missing-attribute errors are not actual methods.
def pinnedMethods : List String :=
  ["add", "clear", "difference", "discard", "intersection", "issubset", "issuperset",
   "pop", "remove", "symmetric_difference", "union", "update"]

def absentMethods : List String := ["difference_update", "intersection_update", "symmetric_difference_update", "isdisjoint"]

#guard pinnedMethods.all (fun name =>
  ((Lists.Attribute.resolve name).bind (fun selector => selector.bind (.set 0))).any (fun method => method.name == name))
#guard absentMethods.all (fun name => (Lists.Attribute.resolve name).isNone)

private def minus (left right : Lists.Value) : Meaning Lists.Value := (ScalarOp.binary .sub).apply [left, right]

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) => Id.run do
    let read := fun name => published.exports.lookup name
    let some (.set left) := read "left" | return false
    let some (.set right) := read "right" | return false
    let reached := { state with iterators := [left, right, 91] }
    let call := fun addr operand => minus (.set addr) operand reached
    let .ok (.set fresh) next := call left (.set right) | return false
    let .ok (.set self) selfResult := call left (.set left) | return false
    let .ok _ mutated := GoSet.addAt self (int 22) selfResult | return false
    let sameFrame := fun (final : State) => final.iterators == reached.iterators &&
      final.heap.toList.take reached.heap.size == reached.heap.toList
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      read "alias" == some (.set left) && fresh == reached.heap.size && self == fresh &&
      next.heap.size == reached.heap.size + 1 && sameFrame next && sameFrame selfResult && sameFrame mutated &&
      selfResult.heap[self]? == some ⟨.set [], false⟩ &&
      mutated.heap[self]? == some ⟨.set [int 22], false⟩ &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

-- Host-only typed faults, operand/receiver priority and the per-input caps.
#guard (Id.run do
  let bad : Lists.Value := .tuple 97
  let check := fun (heap : Heap) operand want =>
    let before : State := { heap, iterators := [0,1,91] }
    match minus (.set 0) operand before with
    | .error error reached => error == want && reached.heap == heap && reached.iterators == before.iterators
    | _ => false
  let empty : Cell := ⟨.set [], true⟩
  let tooMany : Cell := ⟨.set (List.replicate 1024 (int 0) ++ [bad]), true⟩
  return check #[] (int 3) (.scalarOperation (.binaryType .sub)) &&
    check #[] (.set 1) (.danglingAddress 1) &&
    check #[⟨.list [], false⟩, empty] (.set 1) (.wrongCellKind 0) &&
    check #[empty, ⟨.list [], false⟩] (.set 1) (.wrongCellKind 1) &&
    check #[⟨.set [.list 97], true⟩, ⟨.set [bad], true⟩] (.set 1) (.unhashableKey (.list 97)) &&
    check #[⟨.set [int 0], true⟩, ⟨.set [int 0, bad], true⟩] (.set 1) (.setKeyProfile bad) &&
    check #[tooMany, empty] (.set 1) .setWorkLimit && check #[empty, tooMany] (.set 1) .setWorkLimit)

-- Surviving left-side payload and zero bits are not reconstructed from codes.
#guard (Id.run do
  let a : Lists.Value := .scalar (.float 0x7ff8000000000042)
  let zero : Lists.Value := .scalar (.float 0x8000000000000000)
  let prior : State := { heap := #[⟨.set [a, int 7, zero], false⟩, ⟨.set [.scalar (.float 0x401c000000000000)], false⟩], iterators := [0,1] }
  let .ok (.set fresh) final := minus (.set 0) (.set 1) prior | return false
  return fresh == 2 && final.heap[fresh]? == some ⟨.set [a, zero], false⟩ && final.iterators == prior.iterators)

end Silmaril.Languages.Starlark.Frontend.Module.SetMinusChecks
