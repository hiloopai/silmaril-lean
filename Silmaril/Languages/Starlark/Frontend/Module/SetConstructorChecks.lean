module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetConstructorChecks

open Lists
open Modules (globalSlot)

def enabled : Functions.Lowering.Resolve.Profile := { set := true }

def shadowSource : String := "def set(x):\n    return x\nout = set(17)\n"

private def setup : String := "events = []\ndef note(n, v):\n    events.append(n)\n    return v\n"

def successSource : String := setup ++ r#"
ctor = set
values = [3, 1.0, 1, -0.0, 0, True, None, 2]
def prepare():
    events.append(2)
    values.append(4)
    return values
def make(x = set()):
    out = set((9, 8, 9))
    return (x, out)
def shadow(set):
    return set(19)
def echo(x):
    return x
empty = set()
ordered = note(1, ctor)(prepare())
spread = ctor(*[(5, 6, 5)], **{})
pair = make()
from_default = pair[0]
from_body = pair[1]
alias = ordered
shadowed = shadow(echo)
kind = type(ordered)
at_limit = set([0]*1024)
grown = set([9,8,7,6,5,4,3,2,1,0,9,10,11,12,13,14,15,16,17])
"#

def members : List (String × List String) :=
  [("empty", []), ("ordered", ["3", "1.0", "-0.0", "True", "None", "2", "4"]),
    ("spread", ["5", "6"]), ("from_default", []), ("from_body", ["9", "8"]),
    ("at_limit", ["0"]), ("grown", ["9", "8", "7", "6", "5", "4", "3", "2", "1", "0",
      "10", "11", "12", "13", "14", "15", "16", "17"])]

structure Fault where
  name : String
  source : String
  effects : List Int
  checked : Error → Bool
  go : Except String (List String)

private def fault (name call : String) (effects : List Int) (checked : Error → Bool)
    (go : Except String (List String)) : Fault :=
  ⟨name, setup ++ "out = " ++ call ++ "\nafter = note(9, 9)\n", effects, checked, go⟩

def faults : List Fault :=
  [fault "keyword" "note(0, set)(note(1, 7), note(2, 8), k=note(3, 9))" [0,1,2,3]
     (· == .builtinKeyword .set "k") (.error "set: unexpected keyword arguments"),
   fault "arity" "set(note(1, 7), note(2, 8))" [1,2]
     (· == .builtinArity .set 0 1 2) (.error "set: got 2 arguments, want at most 1"),
   fault "projection" "set(note(1, 7))" [1]
     (· == .setOperand (.scalar (.int 7))) (.error "set: for parameter 1: got int, want iterable"),
   fault "key" "set(note(1, [3, [], {}]))" [1]
     (fun | .unhashableKey (.list _) => true | _ => false) (.error "set: unhashable type: list"),
   fault "argument" "set(note(1, 7), note(2, 8)//0, k=note(3, 9))" [1,2]
     (· == .scalarOperation (.zeroDivisor .floorDiv)) (.error "floored division by zero"),
   fault "work" "set(note(1, [0]*1025))" [1]
     (· == .setWorkLimit) (.ok ["0"]),
   fault "work_before_key" "set(note(1, [0]*1024 + [[]]))" [1]
     (· == .setWorkLimit) (.error "set: unhashable type: list"),
   fault "text" "set(note(1, [3, 'text']))" [1]
     (· == .setKeyProfile (.string "text")) (.ok ["3", "\"text\""]),
   fault "iterable" "set(note(1, range(2)))" [1]
     (fun | .setOperand (.range _) => true | _ => false) (.ok ["0", "1"])]

private def checkEvents (heap : Heap) (events : Lists.Value) (frozen : Bool) (expected : List Int) : Bool :=
  match events with
  | .list addr =>
    match heap[addr]? with
    | some ⟨.list actual, flag⟩ => flag == frozen && actual == expected.map (fun i => .scalar (.int i))
    | _ => false
  | _ => false

private def checkFault (item : Fault) : Bool := Id.run do
  let .ok parsed := parseUtf8 item.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands (profile := enabled) | return false
  let caller : State := { iterators := [91] }
  let .ok (.error (.runtime error) reached) := parsed.run enabled | return false
  let .error (.runtime sameError) residual :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { residual with slots := (Modules.enter resolved.source caller).slots }
  let .ok events := frame.bindingValue (globalSlot "events") | return false
  return item.checked error && sameError == error && residual.iterators == caller.iterators &&
    reached.heap == residual.heap && checkEvents frame.heap events false item.effects &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone &&
    (frame.bindingValue (globalSlot "after")).toOption.isNone &&
    !frame.heap.any (fun cell => match cell.contents with | .set _ => true | _ => false)

/-- Observe and render only individual scalar members, never the set value. -/
def observe (heap : Heap) (value : Lists.Value) : Option (List String) := do
  let .set address := value | none
  let (values, true) ← (GoSet.Runtime.readCell heap address).toOption | none
  values.mapM fun member => do
    let text ← (Functions.Builtins.stringRenderIn heap .repr member).toOption
    let bytes ← text.stringBytes?
    String.fromUTF8? ⟨bytes⟩

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard ([{}, enabled] : List Functions.Lowering.Resolve.Profile).all fun profile =>
  match runUtf8 shadowSource.toUTF8 profile with
  | .ok (.ok published _) => published.exports.lookup "out" == some (.scalar (.int 17))
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published state) =>
    let get (name : String) := published.exports.lookup name
    get "ctor" == some (.builtin .set) && get "alias" == get "ordered" && get "empty" != get "from_default" &&
      get "shadowed" == some (.scalar (.int 19)) && get "kind" == some (.string "set") &&
      (get "events").any (fun value => checkEvents state.heap value true [1,2]) &&
      members.all (fun (name, expected) => (get name >>= observe state.heap) == some expected)
  | _ => false

#guard faults.all checkFault

end Silmaril.Languages.Starlark.Frontend.Module.SetConstructorChecks
