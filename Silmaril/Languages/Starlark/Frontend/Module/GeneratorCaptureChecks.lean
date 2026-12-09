module

public import Silmaril.Languages.Starlark.Frontend.Module.LambdaComprehensionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.GeneratorCaptureChecks

open Lists Functions Modules

-- The original reuse counterexample is emitted unchanged by the predecessor.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"lifetime", r#"f = lambda rows: [[(lambda saved=y: (y, saved)) for y in row if y < 4] for row in rows]
first = f([[1, 2], [], [3, 4], []])
second = f([[8, 2], [1]])
out = (first[0][0](), first[0][1](), first[1], first[2][0](), first[3], second[0][0](), second[1][0]())
"#, "shared", some "((4, 1), (4, 2), [], (4, 3), [], (1, 2), (1, 1))", none, "", none⟩,
  ⟨"shadow", r#"f = lambda y: ([[(lambda y=y: y) for y in [i]] for i in [1, 2]], y)
r = f(17)
out = (r[0][0][0](), r[0][1][0](), r[1])
"#, "shared", some "(1, 2, 17)", none, "", none⟩,
  ⟨"empty_and_skipped", r#"events = []
def mark(x): events.append(x); return x
f = lambda use, rows: [[(lambda saved=mark(y): saved) for y in row if y > 0] for row in rows] if use else []
out = (f(False, [[1]]), f(True, []), f(True, [[], [-1], []]))
"#, "shared", some "([], [], [[], [], []])", some "[]", "", none⟩,
  ⟨"yield_default_fault", r#"events = []
def save(v):
    events.append(v)
    return [v][0 if v < 3 else 1]
f = lambda y=41: [[(lambda saved=save(y): (y, saved)) for y in row] for row in [[1, 2], [3]]]
out = f()
"#, "shared", none, some "[1, 2, 3]", "list index 1 out of range [-1:0]", none⟩,
  ⟨"reenter", r#"events = []
def mark(x): events.append(x); return x
f = lambda: [[(lambda saved=mark(y), blocked=f(): saved) for y in row] for row in [[1], [2]]]
out = f()
"#, "shared", none, some "[1]", "function lambda called recursively", none⟩,
  ⟨"single_generator", r#"f = lambda: [(lambda: x) for x in [1, 2]]
out = f()[0]()
"#, "wider", some "2", none, "", some (.unsupported .lambda)⟩,
  ⟨"same_name", r#"f = lambda: [[(lambda: y) for y in [y]] for y in [1, 2]]
r = f()
out = (r[0][0](), r[1][0]())
"#, "wider", some "(2, 2)", none, "", none⟩,
  ⟨"iterable_shadow", r#"f = lambda y: [[(lambda: y) for y in [y]] for i in [1, 2]]
r = f(7)
out = (r[0][0](), r[1][0]())
"#, "wider", some "(7, 7)", none, "", none⟩,
  ⟨"outer_filter", r#"f = lambda: [[(lambda: y) for y in [i]] for i in [1, 2] if i > 0]
r = f()
out = (r[0][0](), r[1][0]())
"#, "wider", some "(2, 2)", none, "", some (.unsupported .lambda)⟩,
  ⟨"extra_generator", r#"f = lambda: [[(lambda: y) for y in [i] for z in [0]] for i in [1, 2]]
r = f()
out = (r[0][0](), r[1][0]())
"#, "wider", some "(2, 2)", none, "", some (.unsupported .lambda)⟩,
  ⟨"duplicate", r#"f = lambda: [[(lambda x, x: y) for y in [i]] for i in [1, 2]]
"#, "invalid", none, none, "duplicate parameter: x", some (.duplicateParameter "x")⟩]

private def integer (n : Int) : Lists.Value := .scalar (.int n)

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (fixture : InlineDefinitionChecks.Fixture) : Bool := Id.run do
  if let some expected := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == expected && (fixture.name != "duplicate" || diagnostic.span.start.column == 26)
  if fixture.category == "wider" then
    let .error (.validation .reusedGeneratorScope) := runUtf8 fixture.source.toUTF8 | return false
    return true
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let sentinel := integer 81
  let caller : State := ({ iterators := [91] } : State).write scratch sentinel
  let (state, err) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let matched := match fixture.name, err with
    | "yield_default_fault", some (.runtime (.indexRange 1 1)) => true
    | "reenter", some (.runtime (.recursiveCall id)) =>
      (do let .function a ← (reached.bindingValue (globalSlot "f")).toOption | none
          let ⟨.function cl, _⟩ ← state.heap[a]? | none
          return cl.declaration == id).getD false
    | _, none => fixture.goError.isEmpty
    | _, _ => false
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == fixture.result

#guard fixtures.all check

-- Run the activated body itself, before call completion could mask leaked
-- guards or a shadowed parameter. The first completed row survives, together
-- with its two closure cells and saved defaults. The rejected item replaced
-- the captured cell before its own default faulted; it did not create a closure.
#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "yield_default_fault") | return false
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
  let parameter := fileSlot "y"
  let some ⟨.list [.list row], false⟩ := stopped.heap[active.heap.size + 2]? | return false
  let some ⟨.list [.function a, .function b], false⟩ := stopped.heap[row]? | return false
  let some ⟨.function one, false⟩ := stopped.heap[a]? | return false
  let some ⟨.function two, false⟩ := stopped.heap[b]? | return false
  let [entry] := one.captures | return false
  let some ⟨.binding (some last), false⟩ := stopped.heap[entry.address]? | return false
  let created := stopped.heap.toList.drop active.heap.size |>.filter fun cell =>
    match cell.contents with | .function _ => true | _ => false
  return stopped.iterators == [91] && stopped.slots parameter == active.slots parameter &&
    (stopped.bindingValue parameter).toOption == some (integer 41) &&
    (stopped.bindingValue Comprehensions.expressionSlot).toOption.isNone &&
    a != b && created.length == 2 && last == integer 3 && two.captures == [entry] &&
    one.defaults.map Prod.snd == [integer 1] && two.defaults.map Prod.snd == [integer 2])

-- The cutoff is in a later default. The first default's effect is reached,
-- both cursors are released, and no partial closure or outer row is installed.
#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "reenter") | return false
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let program := resolved.program
  let .ok () ready := runCommands program (fun _ => none) resolved.source.commands.dropLast
    (enter resolved.source {}) | return false
  let .ok value := ready.bindingValue (globalSlot "f") | return false
  let available := List.range program.size
  let .ok (.closure call) active := prepareExpanded program available ⟨[], []⟩ value
    { ready with iterators := [91] } | return false
  let .error (.recursiveCall id) stopped := denoteBody program (withoutDeclaration available call.id) call.body active
    | return false
  let some ⟨.list [], false⟩ := stopped.heap[active.heap.size + 2]? | return false
  return id == call.id && stopped.iterators == [91] && (stopped.slots (fileSlot "y")).isNone &&
    (stopped.slots (fileSlot "row")).isNone &&
    render { stopped with slots := ready.slots } "events" == some "[1]" &&
    (stopped.heap.toList.drop active.heap.size).all fun cell =>
      match cell.contents with | .function _ => false | _ => true)

end Silmaril.Languages.Starlark.Frontend.Module.GeneratorCaptureChecks
