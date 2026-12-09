module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetIntersectionChecks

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
left = set([1.0, 1, -0.0, 0, None, True, 7, 41])
alias = left
right = set([99, 7, 0, True, 1, False])
saved = note(1, left).intersection
"#

def successSource := setup ++ r#"
def touch():
    events.append(3)
    left.add(8)
    right.add(8)
    return ()
merged = saved(note(2, right), *touch(), **note(4, {}))
forward = repr(merged)
reverse = repr(right.intersection(left))
self = alias.intersection(left)
empty_left = set().intersection(right)
empty_right = right.intersection(set())
self.add(33)
empty_left.add(31)
empty_right.add(32)
merged.remove(True)
merged.add(12)
isolation = repr((left, right, self, empty_left, empty_right, merged))
iteration = repr([x for x in merged])
observed = repr((-0.0 in merged, True in merged, False in merged))
def active(x, y):
    for a in x:
        for b in y:
            result = y.intersection(x)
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
    full = asc.intersection(desc)
    empty = set().intersection(full)
    items = [x for x in full]
    return repr((items[0], items[-1], len(items), len([x for x in empty])))
capacity = boundary()
inf = 1e300 * 1e300
nan = inf - inf
nonfinite = repr(set([nan, -inf, inf]).intersection(set([inf, nan])))
only_method = set([21]).intersection
"#

def expected : List (String × String) :=
  [("forward", "set([7, 0, True, 1, 8])"), ("reverse", "set([1.0, -0.0, True, 7, 8])"),
   ("isolation", "(set([1.0, -0.0, None, True, 7, 41, 8]), set([99, 7, 0, True, 1, False, 8]), set([1.0, -0.0, None, True, 7, 41, 8, 33]), set([31]), set([32]), set([7, 0, 1, 8, 12]))"),
   ("iteration", "[7, 0, 1, 8, 12]"), ("observed", "(True, False, False)"),
   ("active_result", "set([1.0, -0.0, True, 7, 8, 55])"),
   ("capacity", "(1023, 0, 1024, 0)"), ("nonfinite", "set([+inf, nan])")]

def successEffects : List Int := [1,2,3,4]

inductive Failure where
  | receiver | arity (count : Nat) | keyword | argument | integer | listOperand

def Failure.matches (failure : Failure) (error : Lists.Error) : Bool :=
  match failure with
  | .keyword => match error with | .builtinKeyword (.setIntersection _) "key" => true | _ => false
  | .receiver => error == .missingAttribute (.scalar (.int 0)) "intersection"
  | .arity count => match error with | .builtinArity (.setIntersection _) 1 1 supplied => count == supplied | _ => false
  | .argument => error == .indexRange 0 0
  | .integer => error == .setIntersectionOperand (.scalar (.int 3))
  | .listOperand => match error with | .setIntersectionOperand (.list _) => true | _ => false

inductive GoExpected where
  | sharedFault (diagnostic : String)
  | widerFault (diagnostic : String)
  | widerSuccess (exportedText : String)

private def initialText := "set([1.0, -0.0, None, True, 7, 41])"
private def trimmed := "set([-0.0, None, True, 7, 41])"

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
     .keyword, initialText, .sharedFault "intersection: unexpected keyword arguments"⟩,
   ⟨"spread_keyword", "out = saved(note(2, 3), **note(3, {'key': right}))", [1,2,3],
     .keyword, initialText, .sharedFault "intersection: unexpected keyword arguments"⟩,
   ⟨"receiver", "out = note(2, 0).intersection(note(3, right))", [1,2], .receiver, initialText,
     .sharedFault "int has no .intersection field or method"⟩,
   ⟨"argument_fault_before_keyword", "out = saved(note(2, left.pop()), fail(3), key=note(4, right))", [1,2,3],
     .argument, trimmed, .sharedFault "index 0 out of range: empty list"⟩,
   ⟨"zero_after_clear", "out = saved(*note(2, () if left.clear() == None else (right,)))", [1,2],
     .arity 0, "set([])", .sharedFault "intersection: got 0 arguments, want 1"⟩,
   ⟨"arity_over_type", "out = saved(*note(2, (3, note(3, right))))", [1,3,2], .arity 2, initialText,
     .sharedFault "intersection: got 2 arguments, want 1"⟩,
   ⟨"noniterable_after_effect", "out = saved(note(2, 3 if left.pop() == 1 else 4))", [1,2],
     .integer, trimmed, .sharedFault "intersection: for parameter 1: got int, want iterable"⟩,
   ⟨"list_refused", "out = repr(saved(note(2, [7, 0, 1, 1.0, 77])))", [1,2], .listOperand, initialText,
     .widerSuccess "set([7, 0, 1])"⟩,
   ⟨"wide_hash_fault_even_empty", "out = set().intersection(note(2, [[]]))", [1,2], .listOperand, initialText,
     .widerFault "intersection: unhashable type: list"⟩,
   ⟨"wide_hash_fault_after_hit", "out = saved(note(2, [1, []]))", [1,2], .listOperand, initialText,
     .widerFault "intersection: unhashable type: list"⟩]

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
    render address == some item.reachedText.toUTF8.data && render right == some "set([99, 7, 0, True, 1, False])".toUTF8.data &&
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
    let some (.builtin (.setIntersection hidden)) := read "only_method" | return false
    let reached := { state with iterators := [left, right, hidden, 91] }
    let call := fun addr operand => Functions.Builtins.invoke (.setIntersection addr) ⟨[operand], []⟩ reached
    let .ok (.set fresh) next := call left (.set right) | return false
    let .ok (.set self) selfResult := call left (.set left) | return false
    let .ok (.set copied) copiedResult := call hidden (.set hidden) | return false
    let .ok _ mutated := GoSet.addAt copied (int 22) copiedResult | return false
    let sameFrame := fun (final : State) => final.iterators == reached.iterators &&
      final.heap.toList.take reached.heap.size == reached.heap.toList
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      read "alias" == some (.set left) && read "saved" == some (.builtin (.setIntersection left)) &&
      reached.heap[hidden]? == some ⟨.set [int 21], true⟩ && fresh == reached.heap.size && self == fresh && copied == fresh &&
      next.heap.size == reached.heap.size + 1 && sameFrame next && sameFrame selfResult && sameFrame mutated &&
      (selfResult.heap[self]?.map Cell.contents) == (reached.heap[left]?.map Cell.contents) &&
      mutated.heap[copied]? == some ⟨.set [int 21, int 22], false⟩ &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

-- Host-only typed faults, operand/receiver priority and the per-input caps.
#guard (Id.run do
  let bad : Lists.Value := .tuple 97
  let check := fun (heap : Heap) operand want =>
    let before : State := { heap, iterators := [0,1,91] }
    match GoSet.intersectionAt 0 operand before with
    | .error error reached => error == want && reached.heap == heap && reached.iterators == before.iterators
    | _ => false
  let empty : Cell := ⟨.set [], true⟩
  let tooMany : Cell := ⟨.set (List.replicate 1024 (int 0) ++ [bad]), true⟩
  return check #[] (int 3) (.setIntersectionOperand (int 3)) &&
    check #[] (.set 1) (.danglingAddress 1) &&
    check #[⟨.list [], false⟩, empty] (.set 1) (.wrongCellKind 0) &&
    check #[empty, ⟨.list [], false⟩] (.set 1) (.wrongCellKind 1) &&
    check #[⟨.set [.list 97], true⟩, ⟨.set [bad], true⟩] (.set 1) (.unhashableKey (.list 97)) &&
    check #[⟨.set [int 0], true⟩, ⟨.set [int 0, bad], true⟩] (.set 1) (.setKeyProfile bad) &&
    check #[tooMany, empty] (.set 1) .setWorkLimit && check #[empty, tooMany] (.set 1) .setWorkLimit)

-- The right-side payload and zero bits survive, even though lookup uses codes.
#guard (Id.run do
  let a : Lists.Value := .scalar (.float 0x7ff8000000000042)
  let b : Lists.Value := .scalar (.float 0x7ff8000000000084)
  let zero : Lists.Value := .scalar (.float 0x8000000000000000)
  let prior : State := { heap := #[⟨.set [int 0, a], false⟩, ⟨.set [b, zero], false⟩], iterators := [0,1] }
  let .ok (.set fresh) final := GoSet.intersectionAt 0 (.set 1) prior | return false
  return fresh == 2 && final.heap[fresh]? == some ⟨.set [b, zero], false⟩ && final.iterators == prior.iterators)

end Silmaril.Languages.Starlark.Frontend.Module.SetIntersectionChecks
