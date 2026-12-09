module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetUnionChecks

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
saved = note(1, left).union
"#

def successSource := setup ++ r#"
def touch():
    events.append(3)
    left.add(6)
    right.add(10)
    return ()
merged = saved(note(2, right), *touch(), **note(4, {}))
joined = repr(merged)
compare_reverse = repr(right.union(left))
self = alias.union(left)
copy = left.union(*(), **{})
empty = set().union()
other = set().union(right)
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
            unioned = y.union(x)
            unioned.add(55)
            return repr(unioned)
active_result = active(left, right)
def boundary():
    lhs = interval(0, 600)
    rhs = interval(400, 1024)
    full = lhs.union(rhs)
    same = full.union(full)
    copy = full.union()
    return repr((len([x for x in full]), [x for x in same][-1], copy.pop(), len([x for x in copy]), len([x for x in full])))
capacity = boundary()
inf = 1e300 * 1e300
nan = inf - inf
nonfinite = repr(set([nan, -inf]).union(set([inf, nan])))
only_method = set([21]).union
"#

def expected : List (String × String) :=
  [("joined", "set([1.0, -0.0, None, True, 7, 6, False, 9, 8, 10])"),
   ("compare_reverse", "set([1, 0, False, True, 9, 8, 10, None, 7, 6])"),
   ("isolation", "(set([1.0, -0.0, None, True, 7, 6]), set([1, 0, False, True, 9, 8, 10]), set([1.0, -0.0, None, True, 7, 6, 99]), set([-0.0, None, True, 7, 6]), set([31]), set([1, 0, False, True, 8, 10]), set([1.0, -0.0, None, 7, 6, False, 9, 8, 10, 12]))"),
   ("iteration", "[1.0, -0.0, None, 7, 6, False, 9, 8, 10, 12]"), ("observed", "(True, False, True)"),
   ("active_result", "set([1, 0, False, True, 9, 8, 10, None, 7, 6, 55])"),
   ("capacity", "(1024, 1023, 0, 1023, 1024)"), ("nonfinite", "set([nan, -inf, +inf])")]

def successEffects : List Int := [1,2,3,4]

inductive Failure where
  | receiver | arity (count : Nat) | keyword | argument | integer | listOperand | capacity

def Failure.matches (failure : Failure) (error : Lists.Error) : Bool :=
  match failure with
  | .keyword => match error with | .builtinKeyword (.setUnion _) "key" => true | _ => false
  | .receiver => error == .missingAttribute (.scalar (.int 0)) "union"
  | .arity count => match error with | .builtinArity (.setUnion _) 0 1 supplied => count == supplied | _ => false
  | .argument => error == .indexRange 0 0
  | .integer => error == .setUnionOperand (.scalar (.int 3))
  | .listOperand => match error with | .setUnionOperand (.list _) => true | _ => false
  | .capacity => error == .setWorkLimit

inductive GoExpected where
  | sharedFault (diagnostic : String)
  | differentFault (diagnostic : String)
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
  [⟨"keyword_over_argument_and_arity", "out = saved(note(2, 3), note(3, []), key=note(4, right))", [1,2,3,4],
     .keyword, initialText, .sharedFault "union: does not accept keyword arguments"⟩,
   ⟨"spread_keyword", "out = saved(note(2, 3), **note(3, {'key': right}))", [1,2,3],
     .keyword, initialText, .sharedFault "union: does not accept keyword arguments"⟩,
   ⟨"receiver", "out = note(2, 0).union(note(3, right))", [1,2], .receiver, initialText,
     .sharedFault "int has no .union field or method"⟩,
   ⟨"argument_fault_before_keyword", "out = saved(note(2, left.pop()), fail(3), key=note(4, right))", [1,2,3],
     .argument, trimmed, .sharedFault "index 0 out of range: empty list"⟩,
   ⟨"noniterable_after_effect", "out = saved(note(2, 3 if left.pop() == 1 else 4))", [1,2],
     .integer, trimmed, .sharedFault "union: argument #1 is not iterable: int"⟩,
   ⟨"list_refused", "out = repr(saved(note(2, [3, 1])))", [1,2], .listOperand, initialText,
     .widerSuccess "set([1.0, -0.0, None, True, 7, 3])"⟩,
   ⟨"two_sets_refused", "out = repr(saved(*note(2, (right, note(3, set([31]))))))", [1,3,2], .arity 2,
     initialText, .widerSuccess "set([1.0, -0.0, None, True, 7, False, 9, 8, 31])"⟩,
   ⟨"arity_over_shape", "out = saved(note(2, 3), note(3, right))", [1,2,3], .arity 2, initialText,
     .differentFault "union: argument #1 is not iterable: int"⟩,
   ⟨"later_go_fault", "out = saved(note(2, right), note(3, 3))", [1,2,3], .arity 2, initialText,
     .differentFault "union: argument #2 is not iterable: int"⟩,
   ⟨"result_capacity", "out = repr(len(note(2, interval(0, 600)).union(note(3, interval(600, 1025)))))",
     [1,2,3], .capacity, initialText, .widerSuccess "1025"⟩]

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

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) => Id.run do
    let read := fun name => published.exports.lookup name
    let some (.set left) := read "left" | return false
    let some (.set right) := read "right" | return false
    let some (.builtin (.setUnion hidden)) := read "only_method" | return false
    let reached := { state with iterators := [left, right, 91] }
    let call := fun addr actual => Functions.Builtins.invoke (.setUnion addr) ⟨actual, []⟩ reached
    let .ok (.set fresh) next := call left [.set right] | return false
    let .ok (.set self) selfResult := call left [.set left] | return false
    let .ok (.set copied) copiedResult := call hidden [] | return false
    let .ok _ mutated := GoSet.addAt copied (int 22) copiedResult | return false
    let sameFrame := fun (final : State) => final.iterators == reached.iterators &&
      (final.heap.toList.take reached.heap.size) == reached.heap.toList
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      read "alias" == some (.set left) && read "saved" == some (.builtin (.setUnion left)) &&
      reached.heap[hidden]? == some ⟨.set [int 21], true⟩ &&
      fresh == reached.heap.size && self == fresh && copied == fresh &&
      next.heap.size == reached.heap.size + 1 && sameFrame next && sameFrame selfResult && sameFrame mutated &&
      (selfResult.heap[self]?.map Cell.contents) == (reached.heap[left]?.map Cell.contents) &&
      mutated.heap[copied]? == some ⟨.set [int 21, int 22], false⟩ &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

-- Host-only typed faults, left-before-right member checks, and cap refusals.
#guard (Id.run do
  let bad : Lists.Value := .tuple 97
  let check := fun (heap : Heap) operand want =>
    let before : State := { heap, iterators := [0,1,91] }
    match GoSet.unionAt 0 operand before with
    | .error error reached => error == want && reached.heap == heap && reached.iterators == before.iterators
    | _ => false
  let empty : Cell := ⟨.set [], true⟩
  let tooMany : Cell := ⟨.set (List.replicate 1024 (int 0) ++ [bad]), true⟩
  return check #[] (some (.set 1)) (.danglingAddress 0) &&
    check #[⟨.list [], false⟩] none (.wrongCellKind 0) &&
    check #[empty] (some (.set 1)) (.danglingAddress 1) &&
    check #[empty, ⟨.list [], false⟩] (some (.set 1)) (.wrongCellKind 1) &&
    check #[empty, ⟨.set [bad], true⟩] (some (.set 1)) (.setKeyProfile bad) &&
    check #[⟨.set [bad], true⟩] (some (int 3)) (.setKeyProfile bad) &&
    check #[tooMany, empty] (some (.set 1)) .setWorkLimit &&
    check #[empty, tooMany] (some (.set 1)) .setWorkLimit)

-- Verify stored representatives without using text or key equality.
#guard (Id.run do
  let a : Lists.Value := .scalar (.float 0x7ff8000000000042)
  let b : Lists.Value := .scalar (.float 0x7ff8000000000084)
  let zero : Lists.Value := .scalar (.float 0x8000000000000000)
  let prior : State := { heap := #[⟨.set [a, zero], false⟩, ⟨.set [b, int 0], false⟩], iterators := [0,1] }
  let .ok (.set fresh) final := GoSet.unionAt 0 (some (.set 1)) prior | return false
  return fresh == 2 && final.heap[fresh]? == some ⟨.set [a, zero], false⟩ && final.iterators == prior.iterators)

end Silmaril.Languages.Starlark.Frontend.Module.SetUnionChecks
