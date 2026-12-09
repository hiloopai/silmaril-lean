module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Denotation.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetIndexSiblingsChecks

open Functions Lists Modules

private def enabled : Functions.Lowering.Resolve.Profile := { set := true }
private def pre : String := r#"events = []
old = set([1.0, -0.0, 7.0, 17])
right = set([8, 0, 1, 9.0])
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
  family : String
  label : String
  op : AugmentedOp
  tail : String
  expected : List String
  fault : Option String := none
  wider : Option (List String) := none

def observed : List String := ["events", "cells", "holder", "old", "right"]
def Fixture.source (f : Fixture) : String := pre ++ f.tail

private def oldText := "set([1.0, -0.0, 7.0, 17])"
private def rightText := "set([8, 0, 1, 9.0])"
private def reached (events cells : String) : List String := [events, cells, "[" ++ cells ++ "]", oldText, rightText]
private def unchanged (events : String) := reached events ("[" ++ oldText ++ ", set([22])]")

private def casesFor (family token : String) (op : AugmentedOp) (captured grown self integers : String) :
    List Fixture := Id.run do
  let mk := fun label tail expected fault wider => Fixture.mk family label op (tail.replace "@=" (token ++ "=")) expected fault wider
  let rhs := "def rhs():\n    events.append(3)\n    return right\n"
  let direct := fun i => "def f():\n    recv()[index(" ++ i ++ ")] @= rhs()\nf()"
  let active := "def f():\n    for item in cells:\n        recv()[index(0)] @= rhs()\nf()"
  return [
    mk "captured" (r#"def rhs():
    events.append(3)
    holder[0] = alternate
    cells[0] = set([99])
    old.add(6.0)
    right.add(7)
    right.add(10)
    return right
"# ++ direct "0")
      ["[1, 2, 3]", "[" ++ captured ++ ", set([22])]", "[[set([33])]]",
       "set([1.0, -0.0, 7.0, 17, 6.0])", "set([8, 0, 1, 9.0, 7, 10])"] none none,
    mk "renormalized" ("def rhs():\n    events.append(3)\n    cells.append(set([99]))\n    return right\n" ++ direct "-1")
      (reached "[1, 2, 3]" ("[" ++ oldText ++ ", set([22]), " ++ grown ++ "]")) none none,
    mk "self" "recv()[index(0)] @= old\ncells[0].add(44)"
      (reached "[1, 2]" ("[" ++ self ++ ", set([22])]")) none none,
    mk "integer" "def f():\n    values = [13]\n    values[index(0)] @= 6\n    events.append(values[0])\nf()"
      (unchanged ("[2, " ++ integers ++ "]")) none none,
    mk "initial_index" (rhs ++ direct "2") (unchanged "[1, 2]") (some "list index 2 out of range [-2:1]") none,
    mk "shortened_index" ("def rhs():\n    events.append(3)\n    cells.pop(0)\n    return right\n" ++ direct "-2")
      (reached "[1, 2, 3]" "[set([22])]") (some "list index -2 out of range [-1:0]") none,
    mk "active_store" (rhs ++ active) (unchanged "[1, 2, 3]") (some "cannot assign to element of list during iteration") none,
    mk "mixed_before_guard" ("def rhs():\n    events.append(3)\n    return []\n" ++ active) (unchanged "[1, 2, 3]")
      (some ("unknown binary op: set " ++ token ++ " list")) none,
    mk "rhs_failure" ("def rhs():\n    events.append(3)\n    return [][0]\n" ++ direct "0") (unchanged "[1, 2, 3]")
      (some "index 0 out of range: empty list") none]

def fixtures : List Fixture :=
  casesFor "minus" "-" .sub "set([17, 6.0])" "set([22])" "set([44])" "7" ++
  casesFor "amp" "&" .bitAnd "set([0, 1, 7])" "set([])" "set([1.0, -0.0, 7.0, 17, 44])" "4" ++
  casesFor "xor" "^" .bitXor "set([17, 6.0, 8, 9.0, 10])" "set([22, 8, 0, 1, 9.0])" "set([44])"
    "11"

private def correctFault (f : Fixture) (error : Lists.Error) : Bool :=
  match f.label, error with
  | "initial_index", .indexRange 2 2 | "shortened_index", .indexRange (-2) 1
  | "rhs_failure", .indexRange 0 0 | "active_store", .activeIteration _ => true
  | "mixed_before_guard", .augmentedType op (.set _) (.list _) => op == f.op
  | _, _ => false

private def check (f : Fixture) : Bool := Id.run do
  let .ok parsed := parseUtf8 f.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands (profile := enabled) | return false
  let caller : State := { iterators := [91] }
  let (state, expectedOutcome) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, f.fault.isNone && f.wider.isNone)
    | .error (.runtime error) state => (state, correctFault f error && (f.fault.isSome || f.wider.isSome))
    | .error _ state => (state, false)
  let frame := { state with slots := (enter resolved.source caller).slots }
  let render := fun (name : String) => do
    let value ← (frame.bindingValue (globalSlot name)).toOption
    let rendered ← (Builtins.stringRenderIn frame.heap .repr value).toOption
    rendered.stringBytes?
  return expectedOutcome && state.iterators == caller.iterators &&
    observed.map render == f.expected.map (fun text => some text.toUTF8.data)

#guard fixtures.all check

private def int (n : Int) : Lists.Value := .scalar (.int n)

-- Exact words and prefix cells, and the distinction between failed write
-- (retains one append) and a successful write (also changes only the slot).
#guard (Id.run do
  let zero : Lists.Value := .scalar (.float 0x8000000000000000)
  let nanL : Lists.Value := .scalar (.float 0x7ff8000000000042)
  let nanR : Lists.Value := .scalar (.float 0x7ff8000000000084)
  let seven : Lists.Value := .scalar (.float 0x401c000000000000)
  let left : Cell := ⟨.set [zero, nanL, seven, int 3], true⟩
  let right : Cell := ⟨.set [int 8, int 0, nanR, int 3], false⟩
  let list : Cell := ⟨.list [.set 0], false⟩
  let before : State := { heap := #[left, right, list], iterators := [1,91] }
  let frozen := { before with heap := #[left, right, { list with frozen := true }], iterators := [2,1,91] }
  let run := fun op state index => finishIndexAugment (.list 2) (int index) op (.set 0) (.ok (.set 1) state)
  let cases : List (AugmentedOp × List Lists.Value) :=
    [(.sub, [seven]), (.bitAnd, [int 0, nanR, int 3]), (.bitXor, [seven, int 8])]
  return cases.all fun (op, members) => Id.run do
    let fresh : Cell := ⟨.set members, false⟩
    let .ok .next written := run op before 0 | return false
    let refused := fun (state : State) index want =>
      match run op state index with
      | .error error after => error == want && after.heap == state.heap.push fresh && after.iterators == state.iterators
      | _ => false
    return written.heap == #[left, right, ⟨.list [.set 3], false⟩, fresh] && written.iterators == before.iterators &&
      refused frozen 0 (.frozen 2) && refused frozen (-2) (.indexRange (-2) 1) &&
      refused { before with iterators := [2,1,91] } 0 (.activeIteration 2))

-- Input caps and malformed keys preempt even an already invalid store.
-- Difference/intersection are bounded by their source; XOR has a final cap.
#guard (Id.run do
  let full := (List.range 1024).map (int ∘ Int.ofNat)
  let tooBig := full ++ [int 1024]
  let check := fun op left right want =>
    let before : State := { heap := #[⟨.set left, false⟩, ⟨.set right, false⟩, ⟨.list [], true⟩], iterators := [2] }
    match finishIndexAugment (.list 2) (int 0) op (.set 0) (.ok (.set 1) before) with
    | .error error after => error == want && after.heap == before.heap && after.iterators == before.iterators
    | _ => false
  let ops : List AugmentedOp := [.sub, .bitAnd, .bitXor]
  return ops.all (fun op => check op tooBig [] .setWorkLimit && check op [] tooBig .setWorkLimit &&
    check op [.tuple 98] [] (.setKeyProfile (.tuple 98))) && check .bitXor full [int 1024] .setWorkLimit)

end Silmaril.Languages.Starlark.Frontend.Module.SetIndexSiblingsChecks
