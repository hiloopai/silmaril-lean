module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Denotation.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetStagedIndexChecks

open Functions Lists Modules

private def enabled : Functions.Lowering.Resolve.Profile := { set := true }
private def pre : String := r#"events = []
old = set([1.0, -0.0, 7.0])
values = [0, 1]
cells = [old, set([22])]
other = [set([33])]
holder = [cells]
d = {1.0: old, "tail": 2}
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

def observed : List String := ["events", "cells", "holder", "old", "d"]
def Fixture.source (f : Fixture) : String := pre ++ f.tail

private def oldText := "set([1.0, -0.0, 7.0])"
private def editedOld := "set([1.0, -0.0, 7.0, 6.0])"
private def dictText (old : String) := "{1.0: " ++ old ++ ", \"tail\": 2}"
private def initialCells (old : String) := "[" ++ old ++ ", set([22])]"
private def reached (events cells old : String) : List String :=
  [events, cells, "[" ++ cells ++ "]", old, dictText old]
private def unchanged (events : String) := reached events (initialCells oldText) oldText
private def simpleHead := "def head(v):\n    events.append(10 + v)\n    return v\n"
private def someRhs := "set([head(v) for v in values])"

private def casesFor (family token : String) (op : AugmentedOp) (captured grown stored integer : String) :
    List Fixture := Id.run do
  let mk := fun label tail expected fault => Fixture.mk family label op (tail.replace "@=" (token ++ "=")) expected fault
  let direct := fun i => "def f():\n    recv()[index(" ++ i ++ ")] @= " ++ someRhs ++ "\nf()"
  return [
    mk "captured" (r#"def head(v):
    events.append(10 + v)
    if v == 0:
        holder[0] = other
        cells[0] = set([99])
        old.add(6.0)
    return v
def f():
    v = 77
    recv()[index(0)] @= set([head(v) for v in values])
    events.append(v)
f()
"#) ["[1, 2, 10, 11, 77]", initialCells captured, "[[set([33])]]", editedOld, dictText editedOld] none,
    mk "growth" ("def head(v):\n    events.append(10 + v)\n    if v == 1:\n        cells.append(set([99]))\n    return v\n" ++ direct "-1")
      (reached "[1, 2, 10, 11]" ("[" ++ oldText ++ ", set([22]), " ++ grown ++ "]") oldText) none,
    mk "dictionary" (r#"def head(v):
    events.append(10 + v)
    if v == 1:
        d.pop(1.0)
    return v
def f():
    d[[index(k) for k in [1]][0]] @= set([head(v) for v in values])
f()
"#) ["[2, 10, 11]", initialCells oldText, "[" ++ initialCells oldText ++ "]", oldText,
        "{\"tail\": 2, 1: " ++ stored ++ "}"] none,
    mk "integer" "def f():\n    numbers = [13]\n    numbers[0] @= [v for v in [6]][0]\n    events.append(numbers[0])\nf()"
      (unchanged ("[" ++ integer ++ "]")) none,
    mk "read_fault" (simpleHead ++ direct "2") (unchanged "[1, 2]") (some "list index 2 out of range [-2:1]"),
    mk "partial_rhs_fault" ("def head(v):\n    events.append(10 + v)\n    if v == 1:\n        return [][0]\n    old.add(6.0)\n    return v\n" ++ direct "0")
      (reached "[1, 2, 10, 11]" (initialCells editedOld) editedOld) (some "index 0 out of range: empty list"),
    mk "shortened_store" ("def head(v):\n    events.append(10 + v)\n    if v == 1:\n        cells.pop(0)\n    return v\n" ++ direct "-2")
      (reached "[1, 2, 10, 11]" "[set([22])]" oldText) (some "list index -2 out of range [-1:0]"),
    mk "active_store" (simpleHead ++ "def f():\n    for row in cells:\n        recv()[index(0)] @= " ++ someRhs ++ "\nf()")
      (unchanged "[1, 2, 10, 11]") (some "cannot assign to element of list during iteration"),
    mk "mixed" (simpleHead ++ "recv()[index(0)] @= [head(v) for v in values]")
      (unchanged "[1, 2, 10, 11]") (some ("unknown binary op: set " ++ token ++ " list"))]

def fixtures : List Fixture :=
  casesFor "pipe" "|" .bitOr editedOld "set([22, 0, 1])" oldText "15" ++
  casesFor "minus" "-" .sub "set([7.0, 6.0])" "set([22])" "set([7.0])" "7" ++
  casesFor "amp" "&" .bitAnd "set([0, 1])" "set([])" "set([0, 1])" "4" ++
  casesFor "xor" "^" .bitXor "set([7.0, 6.0])" "set([22, 0, 1])" "set([7.0])" "11"

private def correctFault (f : Fixture) (error : Lists.Error) : Bool :=
  match f.label, error with
  | "read_fault", .indexRange 2 2 | "shortened_store", .indexRange (-2) 1
  | "partial_rhs_fault", .indexRange 0 0 | "active_store", .activeIteration _
  | "rhs_cap", .setWorkLimit => true
  | "mixed", .augmentedType op (.set _) (.list _) => op == f.op
  | _, _ => false

private def check (f : Fixture) : Bool := Id.run do
  let .ok parsed := parseUtf8 f.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands (profile := enabled) | return false
  let caller : State := { iterators := [91] }
  let (state, expectedOutcome) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, f.fault.isNone)
    | .error (.runtime error) state => (state, correctFault f error && f.fault.isSome)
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

-- Checked-only: the comprehension visits the tail before the enclosing
-- set constructor refuses the wide RHS. No operation or write runs.
def cutoff : Fixture := ⟨"pipe", "rhs_cap", .bitOr, r#"def head(v):
    if v < 2 or v == 1024:
        events.append(10 + v)
    return v
def f():
    recv()[index(0)] |= set([head(v) for v in range(1025)])
f()
"#, unchanged "[1, 2, 10, 11, 1034]", some "checked-only RHS cap"⟩

#guard check cutoff

open Functions.Comprehensions in
-- Compare the actual comprehension stage with the same stage ending in a
-- no-op. The sole additional allocation survives a rejected final store.
#guard (Id.run do
  let target := fileSlot "cells"
  let source := fileSlot "values"
  let effect := fileSlot "events"
  let item := fileSlot "item"
  let read := fun name => Lists.Code.read (.bound name)
  let receiver : Expression := .plain (.atom (read target))
  let index : Expression := .plain (.atom (.scalar (.int 0)))
  let effectCode := Lists.Code.append (read effect) (read item)
  let head : Lowering.Expr := .atom (.index (.tuple (.cons effectCode (.cons (read item) .empty))) (.scalar (.int 1)))
  let rhsFor := fun head : Lowering.Expr =>
    let comp : ListComp := ⟨[item], .name item, .atom (read source), .yield head⟩
    Expression.callPos (.atom (.builtin .set)) [.list comp]
  let left : Cell := ⟨.set [int 1, int 7], true⟩
  let slot : Cell := ⟨.list [.set 0], false⟩
  let before : State := { heap := #[left, slot, ⟨.list [int 0, int 1], false⟩, ⟨.list [], false⟩], iterators := [91] }
  let before := ((((before.write target (.list 1)).write source (.list 2)).write effect (.list 3)).write item (int 77)).write
    (argumentSlot 0) (int 99)
  let dry := fun rhs => stageIndexAugment receiver index rhs directStages (.total (.atomic .pass))
  let body := fun rhs => augmentIndexCode .bitOr receiver index rhs directStages
  let blocked := { before with iterators := [1,91] }
  let .ok .next reached := denoteBody #[] [] (dry (rhsFor head)) blocked | return false
  let .error (.activeIteration 1) failed := denoteBody #[] [] (body (rhsFor head)) blocked | return false
  let .ok .next stored := denoteBody #[] [] (body (rhsFor head)) before | return false
  let fresh : Cell := ⟨.set [int 1, int 7, int 0], false⟩
  let fault : Lowering.Expr := .atom (.index (.tuple (.cons effectCode .empty)) (read item))
  let .error (.indexRange 1 1) stopped := denoteBody #[] [] (dry (rhsFor fault)) before | return false
  let .error (.indexRange 1 1) aborted := denoteBody #[] [] (body (rhsFor fault)) before | return false
  let frame := fun state : State => (state.bindingValue item).toOption == some (int 77) &&
    (state.bindingValue (argumentSlot 0)).toOption == some (int 99) &&
    (state.bindingValue (argumentSlot 2)).toOption.isNone && (state.bindingValue (argumentSlot 3)).toOption.isNone
  return reached.heap[3]? == some ⟨.list [int 0, int 1], false⟩ &&
    failed.heap == reached.heap.push fresh && failed.iterators == blocked.iterators && frame failed &&
    stored.heap == (reached.heap.push fresh).setIfInBounds 1 ⟨.list [.set reached.heap.size], false⟩ &&
    stored.iterators == before.iterators && frame stored &&
    aborted.heap == stopped.heap && aborted.heap[3]? == some ⟨.list [int 0, int 1], false⟩ &&
    aborted.heap[1]? == some slot && aborted.iterators == before.iterators && frame aborted)

end Silmaril.Languages.Starlark.Frontend.Module.SetStagedIndexChecks
