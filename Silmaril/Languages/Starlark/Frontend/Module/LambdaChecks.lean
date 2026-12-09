module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.LambdaChecks

open Lists Functions Modules

-- Two unchanged excerpts from function.star, with observing calls replacing
-- only the assertion harness; the predecessor lambda source is unchanged.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"corpus_escape", r#"def f():
   return lambda: 1
out = f()()
"#, "shared", (some "1"), none,
    "", none⟩,
  ⟨"corpus_precedence", r#"f = lambda x: 1 if x else 0
x = True
f2 = (lambda x: 1) if x else 0
out = (f(True), f(False), f2(123))
"#, "shared", (some "(1, 0, 1)"), none,
    "", none⟩,
  ⟨"prior_lambda", r#"def outer():
    return lambda x: x
out = outer()(4)
"#, "shared", (some "4"), none,
    "", none⟩,
  ⟨"capture", r#"def outer(x):
    child = lambda saved=x: (x, saved)
    x = 9
    return child
out = outer(5)()
"#, "shared", (some "(9, 5)"), none,
    "", none⟩,
  ⟨"defaults", r#"events = []
def note(x): events.append(x); return x
f = lambda a=note(1), *, b=note(2): (a, b)
out = f(b=4)
"#, "shared", (some "(1, 4)"), (some "[1, 2]"),
    "", none⟩,
  ⟨"placement", r#"events = []
def note(x): events.append(x); return x
def take(a, f, b): return (a, f(), b)
out = take(note(1), lambda x=note(2): x, note(3))
"#, "shared", (some "(1, 2, 3)"), (some "[1, 2, 3]"),
    "", none⟩,
  ⟨"skipped", r#"events = []
def bad(): events.append(9); return [][0]
out = (lambda x=bad(): x) if False else 4
"#, "shared", (some "4"), (some "[]"),
    "", none⟩,
  ⟨"default_fault", r#"events = []
def note(x): events.append(x); return x
def bad(): events.append(2); return [][0]
f = lambda x=note(1), y=bad(), z=note(3): note(9)
out = f()
"#, "shared", none, (some "[1, 2]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"call_body_fault", r#"events = []
def note(x): events.append(x); return x
def bad(x): events.append(x); return [][0]
f = lambda x=note(1): bad(x + 1)
out = f()
"#, "shared", none, (some "[1, 2]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"nested", r#"f = lambda x: lambda: x
out = f(4)()
"#, "shared", (some "4"), none,
    "", none⟩,
  ⟨"collectors", r#"f = lambda a, *args, k=2, **kwargs: (a, args, k, kwargs)
out = f(4, 5, 6, k=7, extra=8)
"#, "shared", some "(4, (5, 6), 7, {\"extra\": 8})", none, "", none⟩,
  ⟨"duplicate", "f = lambda x, x: x\n", "invalid", none, none,
    "duplicate parameter: x", some (.duplicateParameter "x")⟩,
  ⟨"direct", "out = (lambda x=7: x)()\n", "shared", some "7", none, "", none⟩,
  ⟨"shadow", r#"def make():
    len = 12
    f = lambda saved=len: (len, saved)
    len = 14
    return f
f = make()
out = f()
"#, "shared", some "(14, 12)", none, "", none⟩,
  ⟨"nested_default", r#"f = lambda x=(lambda: 3): x()
out = f()
"#, "wider", some "3", none, "", some (.unsupported .lambda)⟩,
  ⟨"comprehension_body", r#"f = lambda xs: [x for x in xs]
out = f([1, 2])
"#, "shared", some "[1, 2]", none, "", none⟩,
  ⟨"bare_filter", "out = [x for x in [1, 2] if lambda: False if x > 1]\n",
    "wider", some "[2]", none, "", some (.expected "an expression")⟩,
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
  let caller : State := { iterators := [91] }
  let (state, matched) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, fixture.goError.isEmpty)
    | .error (.runtime (.indexRange 0 0)) state => (state, !fixture.goError.isEmpty)
    | .error _ state => (state, false)
  let lookup := { state with slots := (enter resolved.source caller).slots }
  let count := state.heap.foldl (fun n cell => match cell.contents with | .function _ => n + 1 | _ => n) 0
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue Comprehensions.expressionSlot).toOption.isNone &&
    render lookup "events" == fixture.events && render lookup "out" == fixture.result &&
    (fixture.name != "skipped" || count == 1) &&
    (fixture.name != "default_fault" || (count == 2 && (lookup.bindingValue (globalSlot "f")).toOption.isNone)) &&
    (fixture.name != "call_body_fault" || (count == 3 && (lookup.bindingValue (globalSlot "f")).toOption.isSome))

#guard fixtures.all check

-- One declaration, two activations and two closure allocations. The published
-- closures share a declaration ID but not an address or saved activation cell.
#guard (Id.run do
  let source := "def make(x): return lambda saved=x: (x, saved)\nf = make(5)\ng = make(9)\n"
  let .ok (.ok moduleValue state) := runUtf8 source.toUTF8 | return false
  let some (.function p) := moduleValue.exports.lookup "f" | return false
  let some (.function q) := moduleValue.exports.lookup "g" | return false
  let some ⟨.function f, true⟩ := state.heap[p]? | return false
  let some ⟨.function g, true⟩ := state.heap[q]? | return false
  let [x] := f.captures | return false
  let [y] := g.captures | return false
  return p != q && f.declaration == g.declaration && x.address != y.address && x.localCell && y.localCell &&
    f.defaults == [(⟨.local, "saved"⟩, .scalar (.int 5))] &&
    g.defaults == [(⟨.local, "saved"⟩, .scalar (.int 9))] &&
    (moduleValue.exports.lookup "lambda").isNone)

#guard (match runUtf8 "f = lambda: f()\nout = f()\n".toUTF8 with
  | .ok (.error (.runtime (.recursiveCall _)) _) => true
  | _ => false)

#guard (Id.run do
  let .ok [⟨_, .assignCall "out" (.call call (.group _ (.lambda span [parameter] none none body)) _)⟩] :=
    parseFileUtf8 "out = (lambda x=7: x)()".toUTF8 | return false
  return span == ⟨⟨7, 1, 8⟩, ⟨20, 1, 21⟩⟩ && parameter.span == ⟨⟨14, 1, 15⟩, ⟨17, 1, 18⟩⟩ &&
    body.span == ⟨⟨19, 1, 20⟩, ⟨20, 1, 21⟩⟩ && call.stop == ⟨23, 1, 24⟩)

#guard (match Frontend.parseFunction "def f():\n    return lambda: 1\n" with
  | .error error => error.kind == .unsupported .lambda
  | _ => false)

end Silmaril.Languages.Starlark.Frontend.Module.LambdaChecks
