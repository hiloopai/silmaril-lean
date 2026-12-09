module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.SetMembershipChecks

open Lists
open Modules (globalSlot)

def enabled : Functions.Lowering.Resolve.Profile := { set := true }

private def setup := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
def fail(tag):
    events.append(tag)
    return [][0]
"#

def shadowSource := r#"
set = [1, '雪']
out = repr((1 in set, '雪' not in set, '雪' in {'雪': 0}, 2 in range(3)))
"#

def shadowExpected := "(True, False, True, True)"

def successSource := setup ++ r#"
make = set
empty = make()
s = make([3, 1.0, -0.0, True, None])
alias = s
box = [empty]
def replace():
    events.append(3)
    box[0] = alias
    return box[0]
def probe(key, target=alias):
    return key in target
def fill():
    values = []
    for i in range(1024):
        values.append(i)
    return make(values)

hits = repr((3 in s, 2 in s, 3 not in s, 2 not in s, 0 in empty, 0 not in empty))
numeric = repr((probe(1), 0 in alias, -0.0 in make([0]), 3.0 in s, 3.25 in s, None in s))
boolean = repr((True in make([1]), False in make([0.0]), 1 in make([True]), True in s))
inf = 1e308 * 1e308
nan = inf - inf
special = repr((nan in make([nan]), inf in make([inf]), -inf not in make([inf]), nan in make([inf])))
wide = make([9007199254740992.0, -9223372036854775808.0, 9223372036854775808.0])
wide_hits = repr((9007199254740992 in wide, 9007199254740993 in wide,
                  -9223372036854775808 in wide, 9223372036854775808 in wide))
ordered = repr(alias)
a = note(1, 1) in note(2, alias)
b = note(4, 2) not in replace()
effects = repr((a, b, 1 in box[0], 1 not in empty))
large = fill()
boundary = repr((0 in large, 1023 in large, 1024 not in large))
"#

-- Go and Lean both read the original representative through the alias;
-- ordering and numeric equality are independent of its printed spelling.
def expected : List (String × String) :=
  [("hits", "(True, False, False, True, False, True)"),
   ("numeric", "(True, True, True, True, False, True)"),
   ("boolean", "(False, False, False, True)"),
   ("special", "(True, True, True, False)"),
   ("wide_hits", "(True, False, True, True)"), ("ordered", "set([3, 1.0, -0.0, True, None])"),
   ("effects", "(True, True, True, True)"), ("boundary", "(True, True, True)")]

inductive FaultKind where
  | unhashable | profile | operand

structure Fault where
  name : String
  source : String
  kind : FaultKind
  events : List Int
  go : Except String String

private def fault (name needle expression : String) (kind : FaultKind) (go : Except String String)
    (events : List Int := [1, 2]) (target := "set()") : Fault :=
  ⟨name, setup ++ "s = " ++ target ++ "\nq = " ++ needle ++ "\nresult = " ++ expression ++
    "\nout = repr(result)\nafter = note(9, 9)\n", kind, events, go⟩

def faults : List Fault :=
  [fault "list_empty" "[]" "note(1, q) in note(2, s)" .unhashable (.error "unhashable type: list"),
   fault "dict_negated" "{}" "note(1, q) not in note(2, s)" .unhashable (.error "unhashable type: dict")
     (target := "set([1])"),
   fault "set_self" "s" "note(1, q) in note(2, s)" .unhashable (.error "unhashable type: set"),
   fault "range" "range(3)" "note(1, q) not in note(2, s)" .unhashable (.error "unhashable: range"),
   fault "left_fault" "[]" "fail(1) in note(2, s)" .operand (.error "index 0 out of range: empty list") [1],
   fault "right_fault" "[]" "note(1, q) not in fail(2)" .operand (.error "index 0 out of range: empty list"),
   fault "text" "'雪'" "note(1, q) in note(2, s)" .profile (.ok "False"),
   fault "raw_text" "''.join(['é'.elems()[0]])" "note(1, q) not in note(2, s)" .profile (.ok "True"),
   fault "tuple" "(1,)" "note(1, q) not in note(2, s)" .profile (.ok "True"),
   fault "tuple_unhashable_leaf" "([], )" "note(1, q) in note(2, s)" .profile (.error "unhashable type: list"),
   fault "function" "note" "note(1, q) in note(2, s)" .profile (.ok "False"),
   fault "method" "events.append" "note(1, q) not in note(2, s)" .profile (.ok "True")]

private def eventsMatch (heap : Heap) (value : Lists.Value) (frozen : Bool) (want : List Int) : Bool :=
  match value with
  | .list addr => heap[addr]? == some ⟨.list (want.map (fun n => .scalar (.int n))), frozen⟩
  | _ => false

private def checkFault (item : Fault) : Bool := Id.run do
  let .ok parsed := parseUtf8 item.source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands (profile := enabled) | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let read := fun name => frame.bindingValue (globalSlot name)
  let .ok events := read "events" | return false
  let .ok key := read "q" | return false
  let .ok (.set address) := read "s" | return false
  let wantError := match item.kind with
    | .unhashable => .unhashableKey key
    | .profile => .setKeyProfile key
    | .operand => .indexRange 0 0
  let members := if item.name = "dict_negated" then [.scalar (.int 1)] else []
  return error == wantError && reached.iterators == caller.iterators && eventsMatch frame.heap events false item.events &&
    frame.heap[address]? == some ⟨.set members, false⟩ &&
    (["result", "out", "after"].all fun name => (read name).toOption.isNone)

#guard match runUtf8 successSource.toUTF8 with
  | .error (.validation (.expression (.lexical (.undefinedName "set")))) => true
  | _ => false

#guard ([{}, enabled] : List Functions.Lowering.Resolve.Profile).all fun profile =>
  match runUtf8 shadowSource.toUTF8 profile with
  | .ok (.ok published _) => published.exports.lookup "out" == some (.string shadowExpected)
  | _ => false

#guard match runUtf8 successSource.toUTF8 enabled with
  | .ok (.ok published reached) =>
    (published.exports.lookup "events").any (fun v => eventsMatch reached.heap v true [1,2,4,3]) &&
      expected.all (fun (name, text) => (published.exports.lookup name >>= Lists.Value.stringBytes?) == some text.toUTF8.data)
  | _ => false

#guard faults.all checkFault

open GoSet.Snapshot in
#guard match contains #[] 0 (.list 1), contains #[⟨.dict [], false⟩] 0 (.list 1),
    contains #[⟨.set [.scalar .none, .tuple 1], false⟩] 0 (.scalar .none),
    contains #[⟨.set (List.replicate 1024 (.scalar .none) ++ [.tuple 1]), true⟩] 0 (.scalar .none) with
  | .error (.danglingAddress 0), .error (.wrongCellKind 0),
      .error (.setKeyProfile (.tuple 1)), .error .setWorkLimit => true
  | _, _, _, _ => false

open Comparison in
#guard let state : State := { heap := #[⟨.set [.scalar .none], true⟩], iterators := [0, 3] }
  match apply .mem (.scalar .none) (.set 0) state, apply .notMem (.list 1) (.set 0) state with
  | .ok (.scalar (.bool true)) ok, .error (.unhashableKey (.list 1)) failed =>
    ok.heap == state.heap && failed.heap == state.heap && ok.iterators == state.iterators && failed.iterators == state.iterators
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module.SetMembershipChecks
