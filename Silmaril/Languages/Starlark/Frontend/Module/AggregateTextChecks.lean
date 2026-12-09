module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Modules (globalSlot)
open Functions.Builtins (stringRenderIn)

private def setup : String := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
saved_repr = repr
saved_str = str
"#

private def deep : String := r#"
def tower(n):
    x = 0
    for _ in range(n):
        x = [x]
    return x
"#

public def aggregateTextSuccess : String := setup ++ deep ++ r#"
empty = repr(()) + repr([])
single = repr((0,))
special = 1e308 * 1e308
negzero = -0.0
nested = str(([None, True, (False, 100000.0)], (-special, special - special), ('雪',)))
child = [1]
parent = (child, child)
before = repr(parent)
raw = ''.join(['é'.elems()[0], '"', '雪'])
def reach():
    child[0] = note(2, negzero)
    child.append(note(3, raw))
    return parent
after = note(1, saved_str)(reach())
plain = repr([raw, ('é',), [1e6, 1e-4]])
depth_edge = repr(tower(64))
byte_edge = repr(['a'*65532])
"#

public def aggregateTextGlobals : List String :=
  ["empty", "single", "nested", "before", "after", "plain", "depth_edge", "byte_edge"]

/-- The same list/tuple spelling in each supported interpolation field. -/
public def aggregateTextFieldAudit : String := r#"
value = (['x'],)
fields = '%s|%r' % (value, value)
brace = '{0}|{0!s}|{0!r}'.format(value)
"#

private def call (text : String) : String := setup ++ "out = " ++ text ++ "\n"

public def aggregateTextFaults : List (String × String) :=
  [("arity", call "saved_str(note(1, []), note(2, ()))"),
   ("cycle_tuple", setup ++ r#"
a = []
a.append((a,))
out = note(1, saved_repr)(note(2, a))
"#),
   ("cycle_cross", setup ++ r#"
a = []
b = [a]
a.append(b)
out = note(1, saved_str)(note(2, b))
"#),
   ("first_leaf", setup ++ r#"
a = []
a.append(a)
bad = range(3)
out = note(1, saved_repr)(note(2, ['a'*65534, bad, a]))
"#),
   ("byte_limit", call "note(1, saved_repr)(note(2, ['a'*65533]))"),
   ("depth_limit", setup ++ deep ++ "out = note(1, saved_repr)(note(2, tower(65)))\n"),
   ("work_limit", setup ++ r#"
def duplicate():
    x = 0
    for _ in range(16):
        x = [x, x]
    return x
out = note(1, saved_repr)(note(2, duplicate()))
"#),
   ("quote_work", setup ++ "s = 'a'*65536\nout = note(1, saved_repr)(note(2, [s, s, s, s, s]))\n")]

private def checksEffects (value : Lists.Value) (heap : Heap) (frozen : Bool) (trace : List Int) : Bool :=
  match value with
  | .list address =>
    match heap[address]? with
    | some ⟨.list actual, isFrozen⟩ => isFrozen == frozen && actual == trace.map (fun n => .scalar (.int n))
    | _ => false
  | _ => false

private def expectedFault (name : String) (frame : State) (error : Error) : Bool :=
  match name, error with
  | "arity", .builtinArity (.stringRender .str) 1 1 2 => true
  | "cycle_tuple", .renderListCycle address => (frame.bindingValue (globalSlot "a")).toOption == some (.list address)
  | "cycle_cross", .renderListCycle address => (frame.bindingValue (globalSlot "b")).toOption == some (.list address)
  | "first_leaf", .builtinType (.stringRender .repr) value =>
    (frame.bindingValue (globalSlot "bad")).toOption == some value
  | "byte_limit", .sequenceSizeLimit 65537 | "depth_limit", .renderDepthLimit
  | "work_limit", .renderWorkLimit | "quote_work", .renderWorkLimit => true
  | _, _ => false

private def checkFault (name source : String) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok events := frame.bindingValue (globalSlot "events") | return false
  return reached.iterators == caller.iterators && checksEffects events frame.heap false [1, 2] &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && expectedFault name frame error

set_option maxRecDepth 2048 in
#guard aggregateTextFaults.all fun (name, source) => checkFault name source

#guard match runUtf8 aggregateTextSuccess.toUTF8 with
  | .ok (.ok published state) =>
    let depth := String.ofList (List.replicate 64 '[') ++ "0" ++ String.ofList (List.replicate 64 ']')
    let cap := "[\"" ++ String.ofList (List.replicate 65532 'a') ++ "\"]"
    let expected := ["()[]", "(0,)", "([None, True, (False, 100000.0)], (-inf, nan), (\"雪\",))", "([1], [1])",
      r#"([-0.0, "\xc3\"雪"], [-0.0, "\xc3\"雪"])"#, r#"["\xc3\"雪", ("é",), [1e+06, 0.0001]]"#, depth, cap]
    (published.exports.lookup "events").any (fun v => checksEffects v state.heap true [1, 2, 3]) &&
      state.iterators.isEmpty && (aggregateTextGlobals.zip expected).all (fun (name, text) =>
        published.exports.lookup name == some (.string text))
  | _ => false

#guard match runUtf8 aggregateTextFieldAudit.toUTF8 with
  | .ok (.ok published _) =>
    let field := r#"(["x"],)"#
    published.exports.lookup "fields" == some (.string (field ++ "|" ++ field)) &&
      published.exports.lookup "brace" == some (.string (field ++ "|" ++ field ++ "|" ++ field))
  | _ => false

-- Malformed host-provided cells use the same reached address faults as other list/tuple reads.
#guard match stringRenderIn #[] .repr (.list 0) with
  | .error (.danglingAddress 0) => true
  | _ => false
#guard match stringRenderIn #[⟨.list [], false⟩] .str (.tuple 0) with
  | .error (.wrongCellKind 0) => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module
