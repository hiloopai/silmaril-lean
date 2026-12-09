module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetPipeChecks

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
def interval(start, stop):
    values = []
    for x in range(start, stop):
        values.append(x)
    return set(values)
left = set([1.0, 1, -0.0, 0, None, True, 7])
alias = left
right = set([1, 0, False, True, 9, 8])
"#

def successSource := setup ++ r#"
def touch():
    events.append(2)
    left.add(6)
    right.add(10)
    return right
merged = note(1, left) | touch()
joined = repr(merged)
compare_reverse = repr(right | left)
self = alias | left
copy = left | set()
empty = set() | set()
other = set() | right
self.add(99)
copy.pop()
empty.add(31)
other.remove(9)
merged.discard(True)
merged.add(12)
isolation = repr((left, right, self, copy, empty, other, merged))
iteration = repr([x for x in merged])
observed = repr((0 in merged, True in merged, False in merged))
def active(x, y):
    for a in x:
        for b in y:
            unioned = y | x
            unioned.add(55)
            return repr(unioned)
active_result = active(left, right)
def boundary():
    lhs = interval(0, 600)
    rhs = interval(400, 1024)
    full = lhs | rhs
    same = full | full
    copy = full | set()
    return repr((len([x for x in full]), [x for x in same][-1], copy.pop(), len([x for x in copy]), len([x for x in full])))
capacity = boundary()
inf = 1e300 * 1e300
nan = inf - inf
nonfinite = repr(set([nan, -inf]) | set([inf, nan]))
method_agreement = repr((left | right, left.union(right)))
integer = repr((5 | 10, -8 | 3))
dict_left = {1: 2, 3: 4}
dict_right = {3: 8, 5: 6}
dicts = repr((dict_left | dict_right, dict_left, dict_right))
"#

def expected : List (String × String) :=
  [("joined", "set([1.0, -0.0, None, True, 7, 6, False, 9, 8, 10])"),
   ("compare_reverse", "set([1, 0, False, True, 9, 8, 10, None, 7, 6])"),
   ("isolation", "(set([1.0, -0.0, None, True, 7, 6]), set([1, 0, False, True, 9, 8, 10]), set([1.0, -0.0, None, True, 7, 6, 99]), set([-0.0, None, True, 7, 6]), set([31]), set([1, 0, False, True, 8, 10]), set([1.0, -0.0, None, 7, 6, False, 9, 8, 10, 12]))"),
   ("iteration", "[1.0, -0.0, None, 7, 6, False, 9, 8, 10, 12]"), ("observed", "(True, False, True)"),
   ("active_result", "set([1, 0, False, True, 9, 8, 10, None, 7, 6, 55])"),
   ("capacity", "(1024, 1023, 0, 1023, 1024)"), ("nonfinite", "set([nan, -inf, +inf])"),
   ("method_agreement", "(set([1.0, -0.0, None, True, 7, 6, False, 9, 8, 10]), set([1.0, -0.0, None, True, 7, 6, False, 9, 8, 10]))"),
   ("integer", "(15, -5)"), ("dicts", "({1: 2, 3: 8, 5: 6}, {1: 2, 3: 4}, {3: 8, 5: 6})")]

def successEffects : List Int := [1,2]

inductive Failure where
  | type | index | capacity

def Failure.matches (failure : Failure) (error : Lists.Error) : Bool :=
  match failure with
  | .type => error == .scalarOperation (.binaryType .bitOr)
  | .index => error == .indexRange 0 0
  | .capacity => error == .setWorkLimit

inductive GoExpected where
  | sharedFault (diagnostic : String)
  | widerSuccess (exportedText : String)

private def initialText := "set([1.0, -0.0, None, True, 7])"
private def trimmed := "set([-0.0, None, True, 7])"

structure Fault where
  name : String
  body : String
  effects : List Int
  failure : Failure
  reachedText : String
  go : GoExpected

def Fault.source (item : Fault) := setup ++ item.body ++ "\nafter = 99\n"

def faults : List Fault :=
  [⟨"set_pipe_list", "out = note(1, left) | note(2, [7.0])", [1,2], .type, initialText,
     .sharedFault "unknown binary op: set | list"⟩,
   ⟨"list_pipe_set", "out = note(1, [7.0]) | note(2, right)", [1,2], .type, initialText,
     .sharedFault "unknown binary op: list | set"⟩,
   ⟨"set_pipe_float_after_pop", "out = note(1, left) | note(2, left.pop())", [1,2], .type, trimmed,
     .sharedFault "unknown binary op: set | float"⟩,
   ⟨"int_pipe_set", "out = note(1, 3) | note(2, right)", [1,2], .type, initialText,
     .sharedFault "unknown binary op: int | set"⟩,
   ⟨"set_pipe_dict", "out = note(1, left) | note(2, {1: 2})", [1,2], .type, initialText,
     .sharedFault "unknown binary op: set | dict"⟩,
   ⟨"dict_pipe_set", "out = note(1, {1: 2}) | note(2, right)", [1,2], .type, initialText,
     .sharedFault "unknown binary op: dict | set"⟩,
   ⟨"left_fault_skips_right", "out = fail(1) | note(2, right)", [1], .index, initialText,
     .sharedFault "index 0 out of range: empty list"⟩,
   ⟨"right_fault_beats_type", "out = note(1, []) | fail(2 if left.pop() == 1 else 3)", [1,2], .index, trimmed,
     .sharedFault "index 0 out of range: empty list"⟩,
   ⟨"result_cap", "def upper():\n    left.add(77)\n    return note(2, interval(600, 1025))\nout = repr(len(note(1, interval(0, 600)) | upper()))",
     [1,2], .capacity, "set([1.0, -0.0, None, True, 7, 77])", .widerSuccess "1025"⟩]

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
    render address == some item.reachedText.toUTF8.data &&
    render right == some "set([1, 0, False, True, 9, 8])".toUTF8.data &&
    (read "alias").toOption == some (.set address) && reached.iterators == caller.iterators &&
    eventsMatch frame.heap events false item.effects && (["out", "after"].all fun n => (read n).toOption.isNone)

private def pipe (left right : Lists.Value) : Meaning Lists.Value := (ScalarOp.binary .bitOr).apply [left, right]

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) => Id.run do
    let read := fun name => published.exports.lookup name
    let some (.set left) := read "left" | return false
    let some (.set right) := read "right" | return false
    let reached := { state with iterators := [left, right, 91] }
    let call := fun addr actual => pipe (.set addr) actual reached
    let .ok (.set fresh) next := call left (.set right) | return false
    let .ok (.set self) selfResult := call left (.set left) | return false
    let .ok _ mutated := GoSet.addAt self (int 22) selfResult | return false
    let sameFrame := fun (final : State) => final.iterators == reached.iterators &&
      (final.heap.toList.take reached.heap.size) == reached.heap.toList
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      read "alias" == some (.set left) && fresh == reached.heap.size && self == fresh &&
      next.heap.size == reached.heap.size + 1 && sameFrame next && sameFrame selfResult && sameFrame mutated &&
      (selfResult.heap[self]?.map Cell.contents) == (reached.heap[left]?.map Cell.contents) &&
      mutated.heap[self]?.any (fun cell => !cell.frozen &&
        (match cell.contents with | .set items => items.getLast? == some (int 22) | _ => false)) &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

-- Host-only typed faults, left-before-right member checks, and cap refusals.
#guard (Id.run do
  let bad : Lists.Value := .tuple 97
  let check := fun (heap : Heap) operand want =>
    let before : State := { heap, iterators := [0,1,91] }
    match pipe (.set 0) operand before with
    | .error error reached => error == want && reached.heap == heap && reached.iterators == before.iterators
    | _ => false
  let empty : Cell := ⟨.set [], true⟩
  let tooMany : Cell := ⟨.set (List.replicate 1024 (int 0) ++ [bad]), true⟩
  return check #[] (.set 1) (.danglingAddress 0) &&
    check #[⟨.list [], false⟩] (.set 1) (.wrongCellKind 0) &&
    check #[empty] (.set 1) (.danglingAddress 1) &&
    check #[empty, ⟨.list [], false⟩] (.set 1) (.wrongCellKind 1) &&
    check #[empty, ⟨.set [bad], true⟩] (.set 1) (.setKeyProfile bad) &&
    check #[⟨.set [bad], true⟩] (.set 1) (.setKeyProfile bad) &&
    check #[⟨.set [bad], true⟩] (int 3) (.scalarOperation (.binaryType .bitOr)) &&
    check #[tooMany, empty] (.set 1) .setWorkLimit &&
    check #[empty, tooMany] (.set 1) .setWorkLimit &&
    check #[⟨.set ((List.range 1024).map (int ∘ Int.ofNat)), false⟩, ⟨.set [int 1024], false⟩] (.set 1) .setWorkLimit)

-- Verify stored representatives without using text or key equality.
#guard (Id.run do
  let a : Lists.Value := .scalar (.float 0x7ff8000000000042)
  let b : Lists.Value := .scalar (.float 0x7ff8000000000084)
  let zero : Lists.Value := .scalar (.float 0x8000000000000000)
  let prior : State := { heap := #[⟨.set [a, zero], false⟩, ⟨.set [b, int 0], false⟩], iterators := [0,1] }
  let .ok (.set fresh) final := pipe (.set 0) (.set 1) prior | return false
  return fresh == 2 && final.heap[fresh]? == some ⟨.set [a, zero], false⟩ && final.iterators == prior.iterators)

end Silmaril.Languages.Starlark.Frontend.Module.SetPipeChecks
