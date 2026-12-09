module

public import Silmaril.Languages.Starlark.Frontend.Module.GeneratorCaptureChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.LambdaDefaultChecks

open Lists Functions Modules

-- The original staged_default witness is emitted unchanged by the predecessor.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"order_identity", r#"events = []
def mark(x): events.append(x); return x
def make(items):
    f = lambda a=mark(0), items=[mark(items) for items in items], *, b={k: mark(k) for k in [4, 5]}: (a, items, b)
    items = [9]
    return f
f = make([1, 2])
before = events[:]
saved = f()[1]
saved.append(3)
out = (before, f(), f(7, [8], b={}), saved == f()[1])
"#, "shared", some "([0, 1, 2, 4, 5], (0, [1, 2, 3], {4: 4, 5: 5}), (7, [8], {}), True)",
    some "[0, 1, 2, 4, 5]", "", none⟩,
  ⟨"reached", r#"events = []
def mark(x): events.append(x); return x
f = lambda xs: (lambda y=[mark(x) for x in xs]: y) if xs else (lambda: None)
none = f([])
one = f([1, 2])
two = f([3])
out = (none(), one(), one([0]), two())
"#, "shared", some "(None, [1, 2], [0], [3])", some "[1, 2, 3]", "", none⟩,
  ⟨"nested_default", r#"f = lambda saved=[[x + y for y in [1, 2]] for x in [10, 20]][0]: saved
out = (f(), f([3]))
"#, "shared", some "([11, 12], [3])", none, "", none⟩,
  ⟨"staged_lambda_fault", r#"events = []
xs = [1, 2]
ys = [3, 4]
def note(x):
    events.append(x)
    return [x][0 if x < 4 else 1]
def make(x):
    return (lambda saved=[note(x) for x in xs], bad=[note(x) for x in ys], late=note(9): x)
out = make(41)
"#, "shared", none, some "[1, 2, 3, 4]", "list index 1 out of range [-1:0]", none⟩,
  ⟨"staged_lambda_cutoff", r#"events = []
xs = [1, 2]
def mark(x): events.append(x); return x
def make(x):
    return lambda saved=[mark(x) for x in xs], blocked=[make(mark(y)) for y in [3, 4]], late=mark(9): x
out = make(41)
"#, "shared", none, some "[1, 2, 3]", "function make called recursively", none⟩,
  ⟨"staged_lambda_guard", r#"events = []
xs = [1, 2]
f = lambda saved=[xs.append(x) for x in xs]: saved
out = f()
"#, "shared", none, some "[]", "append: cannot append to list during iteration", none⟩,
  ⟨"generator_staged", r#"f = lambda: [[(lambda saved=[x for x in [i]]: (y, saved)) for y in [i]] for i in [1, 2]]
r = f()
out = (r[0][0](), r[1][0]())
"#, "wider", some "((2, [1]), (2, [2]))", none, "", some (.unsupported .comprehensionPosition)⟩,
  ⟨"module_generator_staged", r#"r = [(lambda saved=[x for x in [i]]: (i, saved)) for i in [1, 2]]
out = (r[0](), r[1]())
"#, "wider", some "((2, [1]), (2, [2]))", none, "", some (.unsupported .comprehensionPosition)⟩,
  ⟨"default_generator_lambda", r#"f = lambda saved=[(lambda: x) for x in [1, 2]]: saved
out = f()[0]()
"#, "wider", some "2", none, "", some (.unsupported .lambda)⟩,
  ⟨"default_duplicate", r#"f = lambda x=[y for y in [1]], x=2: x
"#, "invalid", none, none, "duplicate parameter: x", some (.duplicateParameter "x")⟩]

private def integer (n : Int) : Lists.Value := .scalar (.int n)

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
  let caller : State := ({ iterators := [91] } : State).write scratch (integer 81)
  let (state, err) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let matched := match fixture.name, err with
    | "staged_lambda_fault", some (.runtime (.indexRange 1 1)) => true
    | "staged_lambda_cutoff", some (.runtime (.recursiveCall id)) =>
      (do let .function a ← (reached.bindingValue (globalSlot "make")).toOption | none
          let ⟨.function cl, _⟩ ← state.heap[a]? | none
          return cl.declaration == id).getD false
    | "staged_lambda_guard", some (.runtime (.activeIteration a)) =>
      (reached.bindingValue (globalSlot "xs")).toOption == some (.list a) &&
      (reached.bindingValue (globalSlot "f")).toOption.isNone && render reached "xs" == some "[1, 2]"
    | _, none => fixture.goError.isEmpty
    | _, _ => false
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some (integer 81) &&
    render reached "events" == fixture.events && render reached "out" == fixture.result

#guard fixtures.all check

-- Before the call boundary can mask a leak, both faults have restored the
-- defining frame and iterator stack. The allocated first default remains in
-- the reached heap; the later default and closure installation never run.
private def checkActivatedFailure (name : String) : Bool := Id.run do
  let some fixture := fixtures.find? (·.name == name) | return false
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let program := resolved.program
  let .ok () ready := runCommands program (fun _ => none) resolved.source.commands.dropLast
    (enter resolved.source {}) | return false
  let .ok make := ready.bindingValue (globalSlot "make") | return false
  let available := List.range program.size
  let .ok (.closure call) active := prepareExpanded program available ⟨[integer 41], []⟩ make
    { ready with iterators := [91] } | return false
  let scratch := Comprehensions.defaultSlot (fileSlot "saved")
  let active := active.write scratch (integer 81)
  let .error error stopped := denoteBody program (withoutDeclaration available call.id) call.body active | return false
  let matched := match name, error with
    | "staged_lambda_fault", .indexRange 1 1 => true
    | "staged_lambda_cutoff", .recursiveCall id => id == call.id
    | _, _ => false
  let some ⟨.list accepted, false⟩ := stopped.heap[active.heap.size + 2]? | return false
  let formal := fileSlot "x"
  return matched && accepted == [integer 1, integer 2] && stopped.iterators == [91] &&
    stopped.slots formal == active.slots formal && (stopped.bindingValue formal).toOption == some (integer 41) &&
    (stopped.bindingValue scratch).toOption == some (integer 81) &&
    render { stopped with slots := ready.slots } "events" == fixture.events &&
    (stopped.heap.toList.drop active.heap.size).all fun cell =>
      match cell.contents with | .function _ => false | _ => true

#guard checkActivatedFailure "staged_lambda_fault"
#guard checkActivatedFailure "staged_lambda_cutoff"

end Silmaril.Languages.Starlark.Frontend.Module.LambdaDefaultChecks
