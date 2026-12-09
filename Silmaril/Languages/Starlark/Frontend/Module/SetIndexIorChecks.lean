module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Denotation.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetIndexIorChecks

open Functions Lists Modules

private def enabled : Functions.Lowering.Resolve.Profile := { set := true }

private def pre : String := r#"events = []
old = set([1.0, -0.0, 7])
right = set([1, 0, 8])
cells = [old, set([22])]
alternate = [set([33])]
holder = [cells]
def recv():
    events.append(1)
    return holder[0]
def index(i):
    events.append(2)
    return i
"#

structure Fixture where
  label : String
  tail : String
  expected : List String
  fault : Option String := none
  wider : Option (List String) := none

def observed : List String := ["events", "cells", "holder", "old", "right"]
def Fixture.source (f : Fixture) : String := pre ++ f.tail

private def oldText := "set([1.0, -0.0, 7])"
private def rightText := "set([1, 0, 8])"
private def cellsText := "[set([1.0, -0.0, 7]), set([22])]"
private def unchanged (events : String) : List String :=
  [events, cellsText, "[" ++ cellsText ++ "]", oldText, rightText]

private def rhsValue := "def rhs():\n    events.append(3)\n    return right\n"
private def direct (index : String) := "def f():\n    recv()[index(" ++ index ++ ")] |= rhs()\nf()"

def fixtures : List Fixture := [
  ⟨"captured", r#"def rhs():
    events.append(3)
    holder[0] = alternate
    cells[0] = set([99])
    old.add(6)
    right.add(9)
    return right
def f():
    recv()[index(0)] |= rhs()
f()
"#, ["[1, 2, 3]", "[set([1.0, -0.0, 7, 6, 8, 9]), set([22])]", "[[set([33])]]",
      "set([1.0, -0.0, 7, 6])", "set([1, 0, 8, 9])"], none, none⟩,
  ⟨"renormalized", "def rhs():\n    events.append(3)\n    cells.append(set([99]))\n    return right\n" ++ direct "-1",
    ["[1, 2, 3]", "[set([1.0, -0.0, 7]), set([22]), set([22, 1, 0, 8])]",
     "[[set([1.0, -0.0, 7]), set([22]), set([22, 1, 0, 8])]]", oldText, rightText], none, none⟩,
  ⟨"top_level_self", "recv()[index(0)] |= old\ncells[0].add(44)",
    ["[1, 2]", "[set([1.0, -0.0, 7, 44]), set([22])]", "[[set([1.0, -0.0, 7, 44]), set([22])]]",
      oldText, rightText], none, none⟩,
  ⟨"initial_index", rhsValue ++ direct "2", unchanged "[1, 2]", some "list index 2 out of range [-2:1]", none⟩,
  ⟨"shortened_index", "def rhs():\n    events.append(3)\n    cells.pop(0)\n    return right\n" ++ direct "-2",
    ["[1, 2, 3]", "[set([22])]", "[[set([22])]]", oldText, rightText], some "list index -2 out of range [-1:0]", none⟩,
  ⟨"active_store", rhsValue ++ "def f():\n    for item in cells:\n        recv()[index(0)] |= rhs()\nf()",
    unchanged "[1, 2, 3]", some "cannot assign to element of list during iteration", none⟩,
  ⟨"mixed_before_guard", "def rhs():\n    events.append(3)\n    return []\ndef f():\n    for item in cells:\n        recv()[index(0)] |= rhs()\nf()",
    unchanged "[1, 2, 3]", some "unknown binary op: set | list", none⟩,
  ⟨"rhs_failure", "def rhs():\n    events.append(3)\n    return [][0]\n" ++ direct "0",
    unchanged "[1, 2, 3]", some "index 0 out of range: empty list", none⟩]

private def correctFault (label : String) (error : Lists.Error) : Bool :=
  match label, error with
  | "initial_index", .indexRange 2 2 | "shortened_index", .indexRange (-2) 1
  | "rhs_failure", .indexRange 0 0 | "active_store", .activeIteration _
  | "mixed_before_guard", .augmentedType .bitOr (.set _) (.list _) => true
  | _, _ => false

private def check (f : Fixture) : Bool := Id.run do
  let .ok parsed := parseUtf8 f.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands (profile := enabled) | return false
  let caller : State := { iterators := [91] }
  let (state, failed) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, false == (f.fault.isSome || f.wider.isSome))
    | .error (.runtime error) state => (state, correctFault f.label error && (f.fault.isSome || f.wider.isSome))
    | .error _ state => (state, false)
  let frame := { state with slots := (enter resolved.source caller).slots }
  let render := fun (name : String) => do
    let value ← (frame.bindingValue (globalSlot name)).toOption
    let rendered ← (Builtins.stringRenderIn frame.heap .repr value).toOption
    rendered.stringBytes?
  return failed && state.iterators == caller.iterators &&
    observed.map render == f.expected.map (fun text => some text.toUTF8.data)

#guard fixtures.all check

private def int (n : Int) : Lists.Value := .scalar (.int n)

-- Complete outcomes: only the list slot changes on success. Invalid final
-- index wins over frozen/active guards and retains the already allocated set.
#guard (Id.run do
  let left : Cell := ⟨.set [int 1, int 2], true⟩
  let right : Cell := ⟨.set [int 2, int 3], false⟩
  let fresh : Cell := ⟨.set [int 1, int 2, int 3], false⟩
  let list : Cell := ⟨.list [.set 0], false⟩
  let before : State := { heap := #[left, right, list], iterators := [1,91] }
  let run := fun state index => finishIndexAugment (.list 2) (int index) .bitOr (.set 0) (.ok (.set 1) state)
  let .ok .next written := run before 0 | return false
  let frozen := { before with heap := #[left, right, { list with frozen := true }], iterators := [2,1,91] }
  let refused := fun (state : State) index want =>
    match run state index with
    | .error error after => error == want && after.heap == state.heap.push fresh && after.iterators == state.iterators
    | _ => false
  return written.heap == #[left, right, ⟨.list [.set 3], false⟩, fresh] && written.iterators == before.iterators &&
    refused frozen 0 (.frozen 2) && refused frozen (-2) (.indexRange (-2) 1) &&
    refused { before with iterators := [2,1,91] } 0 (.activeIteration 2))

-- Independently refuse left/right snapshots, final union size, and malformed
-- operands before even an invalid or frozen destination store.
#guard (Id.run do
  let full := (List.range 1024).map (int ∘ Int.ofNat)
  let tooBig := full ++ [int 1024]
  let check := fun left right want =>
    let before : State := { heap := #[⟨.set left, false⟩, ⟨.set right, false⟩, ⟨.list [], true⟩], iterators := [2] }
    match finishIndexAugment (.list 2) (int 0) .bitOr (.set 0) (.ok (.set 1) before) with
    | .error error after => error == want && after.heap == before.heap && after.iterators == before.iterators
    | _ => false
  return check tooBig [] .setWorkLimit && check [] tooBig .setWorkLimit &&
    check full [int 1024] .setWorkLimit && check [.tuple 98] [] (.setKeyProfile (.tuple 98)))

end Silmaril.Languages.Starlark.Frontend.Module.SetIndexIorChecks
