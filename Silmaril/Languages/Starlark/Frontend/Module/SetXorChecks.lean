module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetXorChecks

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
left = set([1.0, 1, -0.0, 0, None, True, 7.0])
alias = left
right = set([0, False, True, 9.0, 1, 8])
"#

def successSource := setup ++ r#"
def touch():
    events.append(2)
    left.add(6)
    right.add(6)
    left.add(17)
    return right
merged = note(1, left) ^ touch()
joined = repr(merged)
compare_reverse = repr(right ^ left)
self = alias ^ left
copy = left ^ set()
empty = set() ^ set()
other = set() ^ right
self.add(99)
copy.add(19)
empty.add(31)
other.add(39)
merged.discard(None)
merged.add(12)
isolation = repr((left, right, self, copy, empty, other, merged))
iteration = repr([x for x in merged])
observed = repr((0 in merged, True in merged, False in merged))
def active(x, y):
    for a in x:
        for b in y:
            exclusive = y ^ x
            exclusive.add(55)
            return repr(exclusive)
active_result = active(left, right)
def boundary():
    lhs = interval(0, 1024)
    hits = lhs ^ set([1024, 0])
    same = lhs ^ lhs
    items = [x for x in hits]
    return repr((items[0], items[-1], len(items), len([x for x in same]), len([x for x in lhs])))
capacity = boundary()
inf = 1e300 * 1e300
nan = inf - inf
nonfinite = repr(set([nan, -inf]) ^ set([inf, nan]))
method_agreement = repr((left ^ right, left.symmetric_difference(right), right ^ left, right.symmetric_difference(left), alias ^ left, alias.symmetric_difference(left)))
integer = repr((6 ^ 11, -3 ^ 7, 4 ^ 4, (1 << 100) ^ ((1 << 100) + 9)))
a = set([-0.0, 5])
b = set([8.0, 7])
disjoint = repr((a ^ b, a.symmetric_difference(b), b ^ a, b.symmetric_difference(a)))
"#

def expected : List (String × String) :=
  [("joined", "set([None, 7.0, 17, False, 9.0, 8])"), ("compare_reverse", "set([False, 9.0, 8, None, 7.0, 17])"),
   ("isolation", "(set([1.0, -0.0, None, True, 7.0, 6, 17]), set([0, False, True, 9.0, 1, 8, 6]), set([99]), set([1.0, -0.0, None, True, 7.0, 6, 17, 19]), set([31]), set([0, False, True, 9.0, 1, 8, 6, 39]), set([7.0, 17, False, 9.0, 8, 12]))"),
   ("iteration", "[7.0, 17, False, 9.0, 8, 12]"), ("observed", "(False, False, True)"),
   ("active_result", "set([False, 9.0, 8, None, 7.0, 17, 55])"),
   ("capacity", "(1, 1024, 1024, 0, 1024)"), ("nonfinite", "set([-inf, +inf])"),
   ("method_agreement", "(set([None, 7.0, 17, False, 9.0, 8]), set([None, 7.0, 17, False, 9.0, 8]), set([False, 9.0, 8, None, 7.0, 17]), set([False, 9.0, 8, None, 7.0, 17]), set([]), set([]))"),
   ("integer", "(13, -6, 0, 9)"),
   ("disjoint", "(set([-0.0, 5, 8.0, 7]), set([-0.0, 5, 8.0, 7]), set([8.0, 7, -0.0, 5]), set([8.0, 7, -0.0, 5]))")]

def successEffects : List Int := [1,2]

inductive Failure where
  | type | index | capacity

def Failure.matches (failure : Failure) (error : Lists.Error) : Bool :=
  match failure with
  | .type => error == .scalarOperation (.binaryType .bitXor)
  | .index => error == .indexRange 0 0
  | .capacity => error == .setWorkLimit

inductive GoExpected where
  | sharedFault (diagnostic : String)
  | widerSuccess (exportedText : String)

private def initialText := "set([1.0, -0.0, None, True, 7.0])"
private def trimmed := "set([-0.0, None, True, 7.0])"

structure Fault where
  name : String
  body : String
  effects : List Int
  failure : Failure
  reachedText : String
  go : GoExpected

def Fault.source (item : Fault) := setup ++ item.body ++ "\nafter = 99\n"

def faults : List Fault :=
  [⟨"set_xor_list", "out = note(1, left) ^ note(2, [7.0])", [1,2], .type, initialText,
     .sharedFault "unknown binary op: set ^ list"⟩,
   ⟨"list_xor_set", "out = note(1, [7.0]) ^ note(2, right)", [1,2], .type, initialText,
     .sharedFault "unknown binary op: list ^ set"⟩,
   ⟨"set_xor_float_after_pop", "out = note(1, left) ^ note(2, left.pop())", [1,2], .type, trimmed,
     .sharedFault "unknown binary op: set ^ float"⟩,
   ⟨"int_xor_set", "out = note(1, 3) ^ note(2, right)", [1,2], .type, initialText,
     .sharedFault "unknown binary op: int ^ set"⟩,
   ⟨"set_xor_dict", "out = note(1, left) ^ note(2, {1: 2})", [1,2], .type, initialText,
     .sharedFault "unknown binary op: set ^ dict"⟩,
   ⟨"dict_xor_set", "out = note(1, {1: 2}) ^ note(2, right)", [1,2], .type, initialText,
     .sharedFault "unknown binary op: dict ^ set"⟩,
   ⟨"left_fault_skips_right", "out = fail(1) ^ note(2, right)", [1], .index, initialText,
     .sharedFault "index 0 out of range: empty list"⟩,
   ⟨"right_fault_beats_type", "out = note(1, []) ^ fail(2 if left.pop() == 1 else 3)", [1,2], .index, trimmed,
     .sharedFault "index 0 out of range: empty list"⟩,
   ⟨"dictionary_is_not_an_xor_branch", "out = note(1, {1: 2}) ^ note(2, {1: 3})", [1,2], .type, initialText,
     .sharedFault "unknown binary op: dict ^ dict"⟩,
   ⟨"final_cap_after_effect", "def upper():\n    left.add(77)\n    return note(2, interval(600, 1025))\nout = repr(len(note(1, interval(0, 600)) ^ upper()))",
     [1,2], .capacity, "set([1.0, -0.0, None, True, 7.0, 77])", .widerSuccess "1025"⟩]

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
    render right == some "set([0, False, True, 9.0, 1, 8])".toUTF8.data &&
    (read "alias").toOption == some (.set address) && reached.iterators == caller.iterators &&
    eventsMatch frame.heap events false item.effects && (["out", "after"].all fun n => (read n).toOption.isNone)

private def xor (left right : Lists.Value) : Meaning Lists.Value := (ScalarOp.binary .bitXor).apply [left, right]

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) => Id.run do
    let read := fun name => published.exports.lookup name
    let some (.set left) := read "left" | return false
    let some (.set right) := read "right" | return false
    let reached := { state with iterators := [left, right, 91] }
    let call := fun addr actual => xor (.set addr) actual reached
    let .ok (.set fresh) next := call left (.set right) | return false
    let .ok (.set self) selfResult := call left (.set left) | return false
    let .ok _ mutated := GoSet.addAt self (int 22) selfResult | return false
    let sameFrame := fun (final : State) => final.iterators == reached.iterators &&
      (final.heap.toList.take reached.heap.size) == reached.heap.toList
    return (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      read "alias" == some (.set left) && fresh == reached.heap.size && self == fresh &&
      next.heap.size == reached.heap.size + 1 && sameFrame next && sameFrame selfResult && sameFrame mutated &&
      selfResult.heap[self]? == some ⟨.set [], false⟩ &&
      mutated.heap[self]?.any (fun cell => !cell.frozen &&
        (match cell.contents with | .set items => items.getLast? == some (int 22) | _ => false)) &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

-- Right typed read comes before left; left members validate before right members.
-- Each occurrence consumes fuel (even on self-XOR), and the final cap is separate.
#guard (Id.run do
  let bad : Lists.Value := .tuple 97
  let empty : Cell := ⟨.set [], true⟩
  let members := (List.range 1024).map (int ∘ Int.ofNat)
  let tooMany : Cell := ⟨.set (members ++ [bad]), true⟩
  let check := fun (heap : Heap) operand want =>
    let before : State := { heap, iterators := [1,0,91] }
    match xor (.set 0) operand before with
    | .error error reached => error == want && reached.heap == heap && reached.iterators == before.iterators
    | _ => false
  return check #[] (.set 1) (.danglingAddress 1) &&
    check #[⟨.set [bad], false⟩, ⟨.list [], false⟩] (.set 1) (.wrongCellKind 1) &&
    check #[⟨.list [], false⟩, empty] (.set 1) (.wrongCellKind 0) &&
    check #[empty, ⟨.set [bad], true⟩] (.set 1) (.setKeyProfile bad) &&
    check #[⟨.set [bad], true⟩, ⟨.set [.list 98], false⟩] (.set 1) (.setKeyProfile bad) &&
    check #[⟨.set [bad], true⟩] (int 3) (.scalarOperation (.binaryType .bitXor)) &&
    check #[tooMany, empty] (.set 1) .setWorkLimit &&
    check #[empty, tooMany] (.set 1) .setWorkLimit &&
    check #[tooMany] (.set 0) .setWorkLimit &&
    check #[⟨.set members, false⟩, ⟨.set [int 1024], false⟩] (.set 1) .setWorkLimit)

-- Distinct NaN words and numeric zero aliases cancel, while survivors keep their
-- original words and input order, including a signed zero in a disjoint result.
#guard (Id.run do
  let a : Lists.Value := .scalar (.float 0x7ff8000000000042)
  let b : Lists.Value := .scalar (.float 0x7ff8000000000084)
  let zero : Lists.Value := .scalar (.float 0x8000000000000000)
  let seven : Lists.Value := .scalar (.float 0x401c000000000000)
  let prior : State := { heap := #[⟨.set [a, zero, seven], false⟩, ⟨.set [int 0, b, int 8], true⟩, ⟨.set [int 8], false⟩], iterators := [0,2] }
  let .ok (.set fresh) final := xor (.set 0) (.set 1) prior | return false
  let .ok (.set reverse) other := xor (.set 1) (.set 0) prior | return false
  let .ok (.set disjoint) extra := xor (.set 0) (.set 2) prior | return false
  return fresh == 3 && reverse == 3 && disjoint == 3 &&
    final.heap[fresh]? == some ⟨.set [seven, int 8], false⟩ &&
    other.heap[reverse]? == some ⟨.set [int 8, seven], false⟩ &&
    extra.heap[disjoint]? == some ⟨.set [a, zero, seven, int 8], false⟩ &&
    final.iterators == prior.iterators && other.iterators == prior.iterators && extra.iterators == prior.iterators)

end Silmaril.Languages.Starlark.Frontend.Module.SetXorChecks
