module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.NestedDefinitionChecks

open Lists Functions Modules

structure Fixture where
  name : String
  source : String
  result : Option String
  events : Option String
  fault : Option String := none
  unsupported : Option Feature := none

-- The bodies for live_cells, forward_cell, and unbound_cell are unchanged
-- excerpts from pinned go.starlark.net/starlark/testdata/function.star.
def fixtures : List Fixture := [
  ⟨"live_cells", r#"def c():
    list = []
    x = 1
    def d():
      list.append(x) # this use of x observes both assignments
    d()
    x = 2
    d()
    return list
out = c()
"#, (some "[1, 2]"), none, none, none⟩,
  ⟨"forward_cell", r#"def e():
    def f():
      return x # forward reference ok: x is a closure cell
    x = 1
    return f()
out = e()
"#, (some "1"), none, none, none⟩,
  ⟨"unbound_cell", r#"def g():
    def inner():
        return x # fails (x is an uninitialized cell of the enclosing function)
    if False:
        x = 0
    return inner()
out = g()
"#, none, none, (some "local variable x referenced before assignment"), none⟩,
  ⟨"escaped", r#"events = []
def tag(n, value):
    events.append(n)
    return value
def outer(x):
    def middle(y = tag(1, x)):
        def child(z = tag(2, y)):
            return (x, y, z)
        return child
    x = tag(3, 5)
    return middle
m = outer(4)
c = m()
out = c()
"#, (some "(5, 4, 4)"), (some "[1, 3, 2]"), none, none⟩,
  ⟨"default_fault", r#"events = []
def fail():
    events.append(2)
    return [][0]
def f():
    events.append(1)
    def inner(x = fail()):
        events.append(9)
        return x
    events.append(3)
f()
"#, none, (some "[1, 2]"), (some "index 0 out of range: empty list"), none⟩,
  ⟨"inactive", r#"events = []
def fail():
    events.append(9)
    return [][0]
def outer():
    if False:
        def inner(x = fail()):
            return x
    events.append(1)
out = outer()
"#, (some "None"), (some "[1]"), none, none⟩,
  ⟨"inline", r#"def outer():
    def inner(): return 4
    return inner()
out = outer()
"#, (some "4"), none, none, none⟩,
  ⟨"lambda", r#"def outer():
    return lambda x: x
out = outer()(4)
"#, (some "4"), none, none, none⟩,
  ⟨"body_fault", r#"events = []
def note(x):
    events.append(x)
    return x
def outer():
    def child(x = note(1)):
        events.append(x + 1)
        return [][0]
    events.append(3)
    return child()
out = outer()
"#, none, (some "[1, 3, 2]"), (some "index 0 out of range: empty list"), none⟩,
  ⟨"keyword_defaults", r#"events = []
def note(x):
    events.append(x)
    return x
def outer():
    def child(x = note(1), *args, y = note(2), **kwargs):
        return (x, args, y, kwargs)
    return child
out = outer()(8, 9, y = 10, rest = 11)
"#, (some "(8, (9,), 10, {\"rest\": 11})"), (some "[1, 2]"), none, none⟩,
  ⟨"loop_defs", r#"def outer():
    cells = []
    for x in [1, 2]:
        def child(saved = x):
            return (x, saved)
        cells.append(child)
    return (cells[0](), cells[1]())
out = outer()
"#, (some "((2, 1), (2, 2))"), none, none, none⟩,
  ⟨"shadow", r#"events = []
def outer():
    events.append(1)
    x = len([])
    def len(v):
        return 9
    events.append(2)
    return x
out = outer()
"#, none, (some "[1]"), (some "local variable len referenced before assignment"), none⟩,
  ]

private def correctFault (name : String) (error : Lists.Error) : Bool :=
  match name, error with
  | "default_fault", .indexRange 0 0 | "body_fault", .indexRange 0 0 => true
  | "unbound_cell", .uninitialized ⟨.local, "x"⟩ | "shadow", .uninitialized ⟨.local, "len"⟩ => true
  | _, _ => false

private def render (state : State) (name : String) : Option ByteArray := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  return ⟨← rendered.stringBytes?⟩

private def functionCount (state : State) : Nat :=
  state.heap.foldl (fun n cell => match cell.contents with | .function _ => n + 1 | _ => n) 0

private def check (f : Fixture) : Bool := Id.run do
  if let some feature := f.unsupported then
    let .error (.frontend diagnostic) := runUtf8 f.source.toUTF8 | return false
    return diagnostic.kind == .unsupported feature
  let .ok parsed := parseUtf8 f.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let (state, ran) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, f.fault.isNone)
    | .error (.runtime error) state => (state, f.fault.isSome && correctFault f.name error)
    | .error _ state => (state, false)
  let lookup := { state with slots := (enter resolved.source caller).slots }
  let eventValue := render lookup "events"
  return ran && state.iterators == caller.iterators && (state.slots (fileSlot "child")).isNone &&
    eventValue.map ByteArray.data == f.events.map (·.toUTF8.data) &&
    (render lookup "out").map ByteArray.data == f.result.map (·.toUTF8.data) &&
    (f.name != "default_fault" || functionCount state == 2) &&
    (f.name != "body_fault" || functionCount state == 3)

#guard fixtures.all check

private def localBinding (name : String) : Binding := ⟨.local, name⟩
private def int (n : Int) : Lists.Value := .scalar (.int n)

-- Independent of Go's private heap layout: the escaped grandchild forwards
-- the original live address and retains its own earlier evaluated default.
#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "escaped") | return false
  let .ok (.ok published state) := runUtf8 fixture.source.toUTF8 | return false
  let some (.function m) := published.exports.lookup "m" | return false
  let some (.function c) := published.exports.lookup "c" | return false
  let some ⟨.function middle, true⟩ := state.heap[m]? | return false
  let some ⟨.function child, true⟩ := state.heap[c]? | return false
  let some mx := middle.captures.find? (·.binding == localBinding "x") | return false
  let some cx := child.captures.find? (·.binding == localBinding "x") | return false
  let some cy := child.captures.find? (·.binding == localBinding "y") | return false
  return mx.address == cx.address && mx.localCell && cx.localCell && cy.localCell &&
    state.heap[cx.address]? == some ⟨.binding (some (int 5)), true⟩ &&
    state.heap[cy.address]? == some ⟨.binding (some (int 4)), true⟩ &&
    middle.defaults == [(localBinding "y", int 4)] && child.defaults == [(localBinding "z", int 4)])

-- The isolated scalar-function entry point has not changed its grammar.
#guard (match Frontend.parseFunction "def f():\n    def child():\n        pass\n" with
  | .error diagnostic => diagnostic.kind == .unsupported .compoundStatement
  | .ok _ => false)

end Silmaril.Languages.Starlark.Frontend.Module.NestedDefinitionChecks
