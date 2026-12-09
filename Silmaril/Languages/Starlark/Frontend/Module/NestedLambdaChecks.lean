module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.NestedLambdaChecks

open Lists Functions Modules

-- fibgen is the byte-identical declaration from pinned function.star:65.
-- The observing function does not use the corpus recursion option or harness.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"corpus_fibgen", r#"fibgen = lambda fib: lambda x: (x if x<2 else fib(x-1)+fib(x-2))
def base(x): return x * 2
f = fibgen(base)
out = (f(0), f(1), f(4))
"#, "shared", (some "(0, 1, 10)"), none,
    "", none⟩,
  ⟨"prior_nested", r#"f = lambda x: lambda: x
out = f(4)()
"#, "shared", (some "4"), none,
    "", none⟩,
  ⟨"forward", r#"def make():
    value = 5
    mid = lambda: lambda saved=value: (value, saved)
    value = 8
    child = mid()
    value = 9
    return child
out = make()()
"#, "shared", (some "(9, 8)"), none,
    "", none⟩,
  ⟨"default_only", r#"def make():
    v = 2
    f = lambda: lambda saved=v: saved
    v = 6
    g = f()
    v = 9
    return g
out = make()()
"#, "shared", (some "6"), none,
    "", none⟩,
  ⟨"shadow", r#"def make():
    value = 4
    mid = lambda value=value: lambda saved=value: (value, saved)
    value = 9
    return (mid()(), mid(7)())
out = make()
"#, "shared", (some "((4, 4), (7, 7))"), none,
    "", none⟩,
  ⟨"triple", r#"f = lambda x: lambda y: lambda: (x, y)
mid = f(11)
child = mid(7)
other = mid(3)
out = (child(), other())
"#, "shared", (some "((11, 7), (11, 3))"), none,
    "", none⟩,
  ⟨"branch", r#"events = []
def mark(x): events.append(x); return x
f = lambda yes: (lambda a=mark(1): a) if yes else (lambda a=mark(2): a)
left = f(False)
right = f(True)
out = (left(), right())
"#, "shared", (some "(2, 1)"), (some "[2, 1]"),
    "", none⟩,
  ⟨"skipped", r#"events = []
def mark(x): events.append(x); return x
f = lambda: False and (lambda a=mark(1): a) or (lambda a=mark(2): a)
out = f()()
"#, "shared", (some "2"), (some "[2]"),
    "", none⟩,
  ⟨"siblings", r#"events = []
def mark(x): events.append(x); return x
f = lambda: (lambda x=mark(1): x, lambda y=mark(2): y)
pair = f()
out = (pair[0](), pair[1]())
"#, "shared", (some "(1, 2)"), (some "[1, 2]"), "", none⟩,
  ⟨"inner_default_fault", r#"events = []
def mark(x): events.append(x); return x
f = lambda: lambda first=mark(1), bad=[][0], last=mark(3): first
out = f()
"#, "shared", none, (some "[1]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"inner_body_fault", r#"events = []
def mark(x): events.append(x); return x
f = lambda: lambda saved=mark(1): (mark(2), [][0], mark(3))
child = f()
out = child()
"#, "shared", none, (some "[1, 2]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"reenter", r#"events = []
def mark(x): events.append(x); return x
f = lambda: lambda saved=mark(1), again=f(), later=mark(3): saved
out = f()
"#, "shared", none, (some "[1]"),
    "function lambda called recursively", none⟩,
  ⟨"duplicate_nested", r#"f = lambda: lambda x, x: x
"#, "invalid", none, none,
    "duplicate parameter: x", (some (.duplicateParameter "x"))⟩,
  ⟨"mixed_staged_body", r#"f = lambda: (lambda: 7, [x for x in [2]])
out = f()[0]()
"#, "shared", (some "7"), none,
    "", none⟩,
  ⟨"staged_nested_default", r#"f = lambda: lambda a=[x for x in [2]]: a
out = f()()
"#, "shared", (some "[2]"), none, "", none⟩,
  ]

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def functionValue (state : State) (name : String) : Option Closure := do
  let .function address ← (state.bindingValue (globalSlot name)).toOption | none
  let ⟨.function closure, _⟩ ← state.heap[address]? | none
  return closure

private def closures (state : State) : List Closure := state.heap.toList.filterMap fun cell =>
  match cell.contents with
  | .function closure => some closure
  | _ => none

private def check (fixture : InlineDefinitionChecks.Fixture) : Bool := Id.run do
  if let some expected := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == expected
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let sentinel := Value.scalar (.int 81)
  let caller : State := ({ iterators := [91] } : State).write scratch sentinel
  let (state, err) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let count := (closures state).length
  let matched := match fixture.name, err with
    | "reenter", some (.runtime (.recursiveCall id)) =>
      (functionValue reached "f").any (fun f => f.declaration == id) && count == 2
    | "inner_default_fault", some (.runtime (.indexRange 0 0)) =>
      (functionValue reached "f").isSome && count == 2
    | "inner_body_fault", some (.runtime (.indexRange 0 0)) =>
      (functionValue reached "f").isSome && (functionValue reached "child").isSome && count == 3
    | _, none => fixture.goError.isEmpty
    | _, _ => false
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == fixture.result &&
    (fixture.name != "skipped" || count == 3) && !resolved.source.globals.contains "lambda"

#guard fixtures.all check

-- Checked-only address observation: the intermediate and escaping closures
-- reference the same live cell; the child's default is the earlier value.
#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "forward") | return false
  let .ok (.ok _ state) := runUtf8 fixture.source.toUTF8 | return false
  let [_, mid, child] := closures state | return false
  let [forwarded] := mid.captures | return false
  let [retained] := child.captures | return false
  let some ⟨.binding (some (.scalar (.int 9))), _⟩ := state.heap[retained.address]? | return false
  return child.declaration < mid.declaration && forwarded.address == retained.address &&
    forwarded.binding == fileSlot "value" && retained.binding == forwarded.binding &&
    forwarded.localCell && retained.localCell && mid.defaults.isEmpty &&
    child.defaults == [(fileSlot "saved", .scalar (.int 8))])

end Silmaril.Languages.Starlark.Frontend.Module.NestedLambdaChecks
