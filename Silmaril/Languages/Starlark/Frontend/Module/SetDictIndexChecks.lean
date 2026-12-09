module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Denotation.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetDictIndexChecks

open Functions Lists Modules

private def enabled : Functions.Lowering.Resolve.Profile := { set := true }
private def pre : String := r#"events = []
old = set([1.0, -0.0, 7.0, 17])
right = set([8, 0, 1, 9.0])
table = {1.0: old, "middle": set([22]), 0: set([33])}
alternate = {1: set([44])}
holder = [table]
keys = [1]
def recv():
    events.append(1)
    return holder[0]
def key(v):
    events.append(2)
    return v
"#

structure Fixture where
  family : String
  label : String
  op : AugmentedOp
  tail : String
  expected : List String
  fault : Option String := none
  wider : Option (List String) := none

def observed : List String := ["events", "table", "holder", "keys", "old", "right"]
def Fixture.source (f : Fixture) : String := pre ++ f.tail

private def oldText := "set([1.0, -0.0, 7.0, 17])"
private def rightText := "set([8, 0, 1, 9.0])"
private def middle := "\"middle\": set([22])"
private def first := "1.0: " ++ oldText
private def last := "0: set([33])"
private def tableText (rows : List String) := "{" ++ String.intercalate ", " rows ++ "}"
private def reached (events : String) (rows : List String) : List String :=
  let table := tableText rows
  [events, table, "[" ++ table ++ "]", "[1]", oldText, rightText]
private def unchanged (events : String) := reached events [first, middle, last]

private def casesFor (family token : String) (op : AugmentedOp) (captured normal zero self integer : String) :
    List Fixture := Id.run do
  let mk := fun label tail expected fault wider => Fixture.mk family label op (tail.replace "@=" (token ++ "=")) expected fault wider
  let rhs := "def rhs():\n    events.append(3)\n    return right\n"
  let direct := fun k => "def f():\n    recv()[key(" ++ k ++ ")] @= rhs()\nf()"
  let active := fun k => "def f():\n    for entry in table:\n        recv()[key(" ++ k ++ ")] @= rhs()\nf()"
  return [
    mk "captured" (r#"def rhs():
    events.append(3)
    holder[0] = alternate
    keys[0] = 0
    table[1] = set([99])
    old.add(6.0)
    right.add(7)
    right.add(10)
    return right
"# ++ direct "keys[0]")
      ["[1, 2, 3]", tableText ["1.0: " ++ captured, middle, last], "[{1: set([44])}]", "[0]",
       "set([1.0, -0.0, 7.0, 17, 6.0])", "set([8, 0, 1, 9.0, 7, 10])"] none none,
    mk "removed" ("def rhs():\n    events.append(3)\n    table.pop(1.0)\n    return right\n" ++ direct "1")
      (reached "[1, 2, 3]" [middle, last, "1: " ++ normal]) none none,
    mk "signed_zero" ("def rhs():\n    events.append(3)\n    table.pop(0)\n    return right\n" ++ direct "-0.0")
      (reached "[1, 2, 3]" [first, middle, "-0.0: " ++ zero]) none none,
    mk "self" "recv()[key(1)] @= old\ntable[1].add(55)"
      (reached "[1, 2]" ["1.0: " ++ self, middle, last]) none none,
    mk "tuple_key" ("pairs = {(1.0, -0.0): old}\npairs[key((1, 0))] @= right\n" ++
        "events.append([k for k in pairs])\nevents.append(pairs[(1, 0)])")
      (unchanged ("[2, [(1.0, -0.0)], " ++ normal ++ "]")) none none,
    mk "integer" "def f():\n    vals = {1.0: 13}\n    vals[key(1)] @= 6\n    events.append(vals[1])\nf()"
      (unchanged ("[2, " ++ integer ++ "]")) none none,
    mk "missing" (rhs ++ active "5") (unchanged "[1, 2]") (some "key 5 not in dict") none,
    mk "invalid" (rhs ++ active "[]") (unchanged "[1, 2]") (some "unhashable type: list") none,
    mk "active_store" (rhs ++ active "1") (unchanged "[1, 2, 3]")
      (some "cannot insert into hash table during iteration") none,
    mk "mixed_before_guard" ("def rhs():\n    events.append(3)\n    return []\n" ++ active "1") (unchanged "[1, 2, 3]")
      (some ("unknown binary op: set " ++ token ++ " list")) none,
    mk "rhs_failure" ("def rhs():\n    events.append(3)\n    return [][0]\n" ++ direct "1") (unchanged "[1, 2, 3]")
      (some "index 0 out of range: empty list") none]

def fixtures : List Fixture :=
  casesFor "pipe" "|" .bitOr "set([1.0, -0.0, 7.0, 17, 6.0, 8, 9.0, 10])" "set([1.0, -0.0, 7.0, 17, 8, 9.0])"
    "set([33, 8, 0, 1, 9.0])" "set([1.0, -0.0, 7.0, 17, 55])" "15" ++
  casesFor "minus" "-" .sub "set([17, 6.0])" "set([7.0, 17])" "set([33])" "set([55])" "7" ++
  casesFor "amp" "&" .bitAnd "set([0, 1, 7])" "set([0, 1])" "set([])" "set([1.0, -0.0, 7.0, 17, 55])" "4" ++
  casesFor "xor" "^" .bitXor "set([17, 6.0, 8, 9.0, 10])" "set([7.0, 17, 8, 9.0])" "set([33, 8, 0, 1, 9.0])" "set([55])" "11"

private def correctFault (f : Fixture) (error : Lists.Error) : Bool :=
  match f.label, error with
  | "missing", .missingKey (.scalar (.int 5)) | "invalid", .unhashableKey (.list _)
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

-- The reached row's representative survives replacement. If no equal row
-- remains, the saved key appends at the end. A failed store retains the append.
#guard (Id.run do
  let negZero : Lists.Value := .scalar (.float 0x8000000000000000)
  let nanL : Lists.Value := .scalar (.float 0x7ff8000000000042)
  let nanR : Lists.Value := .scalar (.float 0x7ff8000000000084)
  let fone : Lists.Value := .scalar (.float 0x3ff0000000000000)
  let seven : Lists.Value := .scalar (.float 0x401c000000000000)
  let left : Cell := ⟨.set [negZero, nanL, seven, int 3], true⟩
  let right : Cell := ⟨.set [int 8, int 0, nanR, int 3], false⟩
  let .ok one := ({} : State).keyOf fone | return false
  let .ok two := ({} : State).keyOf (int 2) | return false
  let row : Entry := ⟨fone, one, .set 0⟩
  let tail : Entry := ⟨int 2, two, .set 1⟩
  let table : Cell := ⟨.dict [row, tail], false⟩
  let before : State := { heap := #[left, right, table], iterators := [1,91] }
  let afterPop := { before with heap := #[left, right, ⟨.dict [tail], false⟩] }
  let frozen := { before with heap := #[left, right, { table with frozen := true }], iterators := [2,1,91] }
  let run := fun op state key => finishIndexAugment (.dict 2) key op (.set 0) (.ok (.set 1) state)
  let cases : List (AugmentedOp × List Lists.Value) :=
    [(.bitOr, [negZero, nanL, seven, int 3, int 8]), (.sub, [seven]), (.bitAnd, [int 0, nanR, int 3]),
     (.bitXor, [seven, int 8])]
  return cases.all fun (op, members) => Id.run do
    let fresh : Cell := ⟨.set members, false⟩
    let .ok .next written := run op before (int 1) | return false
    let .ok .next appended := run op afterPop (int 1) | return false
    let refused := fun (state : State) key want =>
      match run op state key with
      | .error err after => err == want && after.heap == state.heap.push fresh && after.iterators == state.iterators
      | _ => false
    return written.heap == #[left, right, ⟨.dict [{ row with value := .set 3 }, tail], false⟩, fresh] &&
      appended.heap == #[left, right, ⟨.dict [tail, ⟨int 1, one, .set 3⟩], false⟩, fresh] &&
      written.iterators == before.iterators && appended.iterators == afterPop.iterators &&
      refused frozen (int 1) (.frozen 2) &&
      refused { before with iterators := [2,1,91] } (int 1) (.activeIteration 2) &&
      -- Bypassing the earlier read is a host-only control for guard before key validation.
      refused frozen (.list 90) (.frozen 2) && refused before (.list 90) (.unhashableKey (.list 90)))

-- Refused computations never reach even a frozen dictionary's store guard.
#guard (Id.run do
  let full := (List.range 1024).map (int ∘ Int.ofNat)
  let tooBig := full ++ [int 1024]
  let check := fun op left right want =>
    let before : State := { heap := #[⟨.set left, false⟩, ⟨.set right, false⟩, ⟨.dict [], true⟩], iterators := [2] }
    match finishIndexAugment (.dict 2) (int 1) op (.set 0) (.ok (.set 1) before) with
    | .error err after => err == want && after.heap == before.heap && after.iterators == before.iterators
    | _ => false
  let ops : List AugmentedOp := [.bitOr, .sub, .bitAnd, .bitXor]
  return ops.all (fun op => check op tooBig [] .setWorkLimit && check op [] tooBig .setWorkLimit &&
    check op [.tuple 98] [] (.setKeyProfile (.tuple 98))) &&
    check .bitOr full [int 1024] .setWorkLimit && check .bitXor full [int 1024] .setWorkLimit)

end Silmaril.Languages.Starlark.Frontend.Module.SetDictIndexChecks
