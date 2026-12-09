module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.LambdaComprehensionChecks

open Lists Functions Modules

-- The expression on the RHS of corpus_float is byte-identical to the lambda
-- operand of assert.fails at pinned float.star:22.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"corpus_float", r#"f = lambda: [x for x in 0.0]
out = f()
"#, "shared", none, none,
    "float value is not iterable", none⟩,
  ⟨"prior_body", r#"f = lambda xs: [x for x in xs]
out = f([1, 2])
"#, "shared", (some "[1, 2]"), none,
    "", none⟩,
  ⟨"prior_mixed", r#"f = lambda: (lambda: 7, [x for x in [2]])
out = f()[0]()
"#, "shared", (some "7"), none,
    "", none⟩,
  ⟨"capture_and_shadow", r#"events = []
def mark(x): events.append(x); return x
def make():
    live = 4
    items = [1, 2]
    f = lambda saved=mark(live): ([mark((items, live, saved)) for items in items], items, live)
    live = 9
    return f
f = make()
before = events[:]
out = (before, f(), f())
"#, "shared", (some "([4], ([(1, 9, 4), (2, 9, 4)], [1, 2], 9), ([(1, 9, 4), (2, 9, 4)], [1, 2], 9))"), (some "[4, (1, 9, 4), (2, 9, 4), (1, 9, 4), (2, 9, 4)]"),
    "", none⟩,
  ⟨"filter_and_skip", r#"events = []
def mark(x): events.append(x); return x
f = lambda flag: [mark(i) for i in mark([1, 2, 3]) if mark(i > 1)] if flag else 7
out = (f(False), f(True))
"#, "shared", (some "(7, [2, 3])"), (some "[[1, 2, 3], False, True, 2, True, 3]"),
    "", none⟩,
  ⟨"dictionary", r#"events = []
def mark(x): events.append(x); return x
f = lambda: {mark(x % 2): mark(x) for x in [1, 2, 3]}
out = f()
"#, "shared", (some "{1: 3, 0: 2}"), (some "[1, 1, 0, 2, 1, 3]"),
    "", none⟩,
  ⟨"iterable_fault", r#"events = []
def mark(x): events.append(x); return x
f = lambda: [mark(x) for x in (mark(1), [][0], mark(3))]
out = f()
"#, "shared", none, (some "[1]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"head_fault", r#"events = []
xs = [1, 2]
def head(x):
    events.append(x)
    return [x][0 if x == 1 else 1]
f = lambda x=40: [head(x) for x in xs]
out = f()
"#, "shared", none, (some "[1, 2]"),
    "list index 1 out of range [-1:0]", none⟩,
  ⟨"reenter", r#"events = []
def mark(x): events.append(x); return x
f = lambda: [(mark(x), f())[0] for x in [1, 2]]
out = f()
"#, "shared", none, (some "[1]"),
    "function lambda called recursively", none⟩,
  ⟨"mutation_guard", r#"xs = [1, 2]
f = lambda: [xs.append(x) for x in xs]
out = f()
"#, "shared", none, none,
    "append: cannot append to list during iteration", none⟩,
  ⟨"duplicate", r#"f = lambda x, x: [y for y in x]
"#, "invalid", none, none,
    "duplicate parameter: x", (some (.duplicateParameter "x"))⟩,
  ⟨"escaping_generator", r#"f = lambda: [(lambda: x) for x in [1, 2]]
out = f()[0]()
"#, "wider", (some "2"), none,
    "", (some (.unsupported .lambda))⟩,
  ⟨"reused_generator", r#"f = lambda: [[(lambda: y) for y in [i]] for i in [1, 2]]
rows = f()
out = (rows[0][0](), rows[1][0]())
"#, "shared", (some "(2, 2)"), none, "", none⟩,
  ⟨"staged_default", r#"f = lambda saved=[x for x in [2]]: [x for x in saved]
out = f()
"#, "shared", (some "[2]"), none, "", none⟩,
  ⟨"bare_filter", r#"f = lambda: [x for x in [1, 2] if lambda: False if x > 1]
out = f()
"#, "wider", (some "[2]"), none,
    "", (some (.expected "an expression"))⟩,
  ]

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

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
  let f := (reached.bindingValue (globalSlot "f")).toOption
  let matched := match fixture.name, err with
    | "corpus_float", some (.runtime .notIterable) => true
    | "iterable_fault", some (.runtime (.indexRange 0 0)) => true
    | "head_fault", some (.runtime (.indexRange 1 1)) => true
    | "reenter", some (.runtime (.recursiveCall id)) =>
      (do let .function a ← f | none
          let ⟨.function cl, _⟩ ← state.heap[a]? | none
          return cl.declaration == id).getD false
    | "mutation_guard", some (.runtime (.activeIteration a)) =>
      (reached.bindingValue (globalSlot "xs")).toOption == some (.list a) &&
        render reached "xs" == some "[1, 2]"
    | _, none => fixture.goError.isEmpty
    | _, _ => false
  return matched && f.isSome && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == fixture.result

#guard fixtures.all check

-- Inspect the activated body *before* a module/call boundary can mask a
-- leaked iterator or overwritten parameter. The first item's accumulator
-- write survives the second item's fault.
#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "head_fault") | return false
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let program := resolved.program
  let .ok () ready := runCommands program (fun _ => none) resolved.source.commands.dropLast
    (enter resolved.source {}) | return false
  let .ok value := ready.bindingValue (globalSlot "f") | return false
  let available := List.range program.size
  let .ok (.closure call) active := prepareExpanded program available ⟨[], []⟩ value
    { ready with iterators := [91] } | return false
  let .error (.indexRange 1 1) stopped := denoteBody program (withoutDeclaration available call.id) call.body active
    | return false
  let parameter := fileSlot "x"
  let some ⟨.list accepted, false⟩ := stopped.heap[active.heap.size + 2]? | return false
  return stopped.iterators == [91] && stopped.slots parameter == active.slots parameter &&
    (stopped.bindingValue parameter).toOption == some (.scalar (.int 40)) &&
    (stopped.bindingValue Comprehensions.expressionSlot).toOption.isNone &&
    accepted == [.scalar (.int 1)])

end Silmaril.Languages.Starlark.Frontend.Module.LambdaComprehensionChecks
