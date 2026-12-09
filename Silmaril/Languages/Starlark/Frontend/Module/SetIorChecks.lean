module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Denotation.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetIorChecks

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
def combine(x, y):
    old = x
    x |= y
    return (x, old, y)
def touch():
    events.append(1)
    left.add(6)
    right.add(10)
    return right
def effect():
    current = left
    alias = current
    current |= touch()
    return (current, alias)
changed = effect()
current = changed[0]
joined = repr(changed)
compare_reverse = repr(combine(right, left))
def self():
    x = left
    alias = x
    x |= x
    x.add(99)
    return (x, alias)
isolation = repr(self())
def active(x, y):
    for a in x:
        for b in y:
            old = x
            x |= y
            x.add(55)
            return repr((x, old, y))
active_result = active(left, right)
def comprehension(x, y):
    x |= set([v for v in y])
    return repr(x)
staged = comprehension(left, right)
def scalar_and_dict():
    x = -8
    x |= 3
    ys = {1: 2, 3: 4}
    alias = ys
    ys |= {3: 8, 5: 6}
    return repr((x, ys, alias))
nonset = scalar_and_dict()
def boundary():
    x = interval(0, 1024)
    alias = x
    x |= interval(512, 1024)
    x.pop()
    return repr((len([v for v in x]), len([v for v in alias]), alias.pop()))
capacity = boundary()
"#

def expected : List (String × String) :=
  [("joined", "(set([1.0, -0.0, None, True, 7.0, 6, False, 9.0, 8, 10]), set([1.0, -0.0, None, True, 7.0, 6]))"),
   ("compare_reverse", "(set([0, False, True, 9.0, 1, 8, 10, None, 7.0, 6]), set([0, False, True, 9.0, 1, 8, 10]), set([1.0, -0.0, None, True, 7.0, 6]))"),
   ("isolation", "(set([1.0, -0.0, None, True, 7.0, 6, 99]), set([1.0, -0.0, None, True, 7.0, 6]))"),
   ("active_result", "(set([1.0, -0.0, None, True, 7.0, 6, False, 9.0, 8, 10, 55]), set([1.0, -0.0, None, True, 7.0, 6]), set([0, False, True, 9.0, 1, 8, 10]))"),
   ("staged", "set([1.0, -0.0, None, True, 7.0, 6, False, 9.0, 8, 10])"),
   ("nonset", "(-5, {1: 2, 3: 8, 5: 6}, {1: 2, 3: 8, 5: 6})"), ("capacity", "(1023, 1024, 0)")]

def successEffects : List Int := [1]

inductive Failure where
  | index | uninitialized | type (op : AugmentedOp) | capacity

def Failure.matches (failure : Failure) (error : Lists.Error) : Bool :=
  match failure with
  | .index => error == .indexRange 0 0
  | .uninitialized => error == .uninitialized (Modules.fileSlot "current")
  | .type want => match error with | .augmentedType op _ _ => op == want | _ => false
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
  [⟨"name_read_before_rhs", "def f():\n    current |= note(1, right)\nout = f()", [], .uninitialized, initialText,
     .sharedFault "local variable current referenced before assignment"⟩,
   ⟨"rhs_fault_before_dispatch", "def f():\n    current = []\n    current |= fail(1 if left.pop() == 1 else 2)\nout = f()", [1], .index, trimmed,
     .sharedFault "index 0 out of range: empty list"⟩,
   ⟨"set_ior_list_after_pop", "def f():\n    current = left\n    current |= note(1, [left.pop()])\nout = f()", [1], .type .bitOr, trimmed,
     .sharedFault "unknown binary op: set | list"⟩,
   ⟨"int_ior_set", "def f():\n    current = 3\n    current |= note(1, right)\nout = f()", [1], .type .bitOr, initialText,
     .sharedFault "unknown binary op: int | set"⟩,
   ⟨"set_ior_int", "def f():\n    current = left\n    current |= note(1, 3)\nout = f()", [1], .type .bitOr, initialText,
     .sharedFault "unknown binary op: set | int"⟩,
   ⟨"dict_ior_set", "def f():\n    current = {}\n    current |= note(1, right)\nout = f()", [1], .type .bitOr, initialText,
     .sharedFault "unknown binary op: dict | set"⟩,
   ⟨"final_cap_after_effect", "def f():\n    x = interval(0, 600)\n    x |= note(1, interval(600, 1025) if left.pop() == 1 else right)\n    return repr(len(x))\nout = f()",
     [1], .capacity, trimmed, .widerSuccess "1025"⟩]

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

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) => Id.run do
    let read := fun name => published.exports.lookup name
    let some (.set left) := read "left" | return false
    let some (.set right) := read "right" | return false
    let some (.set fresh) := read "current" | return false
    return fresh != left && fresh != right && (read "events").any (fun value => eventsMatch state.heap value true successEffects) &&
      read "alias" == some (.set left) &&
      expected.all (fun (name, text) => (read name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

open Functions in
-- The lexical write may edit an owned binding cell, never either operand.
#guard (Id.run do
  let target := Modules.fileSlot "target"
  let alias := Modules.fileSlot "alias"
  let left : Cell := ⟨.set [int 1], true⟩
  let right : Cell := ⟨.set [int 1, int 2], false⟩
  let before : State := {
    heap := #[left, right, ⟨.binding (some (.set 0)), false⟩]
    slots := fun name => if name == target then some (.owned 2) else none
    bindings := fun name => if name == alias then some (.set 0) else none
    iterators := [1,91] }
  let body : Body := .augmentNameExpr .bitOr target (.atom (.read (.bound (Modules.fileSlot "rhs"))))
  let entered := before.write (Modules.fileSlot "rhs") (.set 1)
  let .ok .next final := denoteBody #[] [] body entered | return false
  return final.heap == #[left, right, ⟨.binding (some (.set 3)), false⟩, ⟨.set [int 1, int 2], false⟩] &&
    (final.bindingValue target).toOption == some (.set 3) && (final.bindingValue alias).toOption == some (.set 0) &&
    final.slots target == before.slots target && final.iterators == before.iterators)

open Functions in
-- Faults at the operator entry preserve the reached target and other effects.
#guard (Id.run do
  let target := Modules.fileSlot "target"
  let effect := Modules.fileSlot "effect"
  let bad : Lists.Value := .tuple 97
  let empty : Cell := ⟨.set [], true⟩
  let members := (List.range 1024).map (int ∘ Int.ofNat)
  let tooMany : Cell := ⟨.set (members ++ [bad]), true⟩
  let check := fun (heap : Heap) want =>
    let before := (({ heap, iterators := [1,0,91] } : State).write target (.set 0)).write effect (int 19)
    match finishNameAugment true .bitOr target (.set 0) (.ok (.set 1) before) with
    | .error error reached => error == want && reached.heap == heap && reached.iterators == before.iterators &&
        (reached.bindingValue target).toOption == some (.set 0) && (reached.bindingValue effect).toOption == some (int 19)
    | _ => false
  return check #[] (.danglingAddress 0) && check #[⟨.list [], false⟩] (.wrongCellKind 0) &&
    check #[⟨.set [bad], true⟩] (.setKeyProfile bad) && check #[empty] (.danglingAddress 1) &&
    check #[empty, ⟨.set [bad], true⟩] (.setKeyProfile bad) &&
    check #[tooMany, empty] .setWorkLimit && check #[empty, tooMany] .setWorkLimit &&
    check #[⟨.set members, false⟩, ⟨.set [int 1024], false⟩] .setWorkLimit)

end Silmaril.Languages.Starlark.Frontend.Module.SetIorChecks
