module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks

open Lists Functions Modules

structure Fixture where
  name : String
  source : String
  category : String
  result : Option String
  events : Option String
  goError : String
  rejected : Option DiagnosticKind

-- `corpus_calls` uses three unchanged definition lines from function.star:73–77.
-- `prior_inline` is unchanged from the indented-definition predecessor.
def fixtures : List Fixture := [
  ⟨"assign_effects", r#"cells = [0]
events = []
def put(x): cells[0] = x;
def emit(x): events.append(x)
put(4)
emit(cells[0])
out = cells[0]
"#, "shared", (some "4"), (some "[4]"),
    "", none⟩,
  ⟨"bare_eof", "def f(): pass;", "shared", none, none,
    "", none⟩,
  ⟨"capture", r#"def outer(x):
    def inner(y = x): return (x, y)
    x = 9
    return inner
f = outer(5)
out = f()
"#, "shared", (some "(9, 5)"), none,
    "", none⟩,
  ⟨"continued", "def add(x): return (x +\n    3); # one logical line\nout = add(7)", "shared", (some "10"), none,
    "", none⟩,
  ⟨"corpus_calls", r#"def map(f, seq): return [f(x) for x in seq]
def double(x): return x+x
def mapdouble(x): return map(double, x)
out = mapdouble([1, 2, 3])
"#, "shared", (some "[2, 4, 6]"), none,
    "", none⟩,
  ⟨"crlf", "def literal(): return \"first;second\"; # comment\r\nout = literal()\r\n", "shared", (some "\"first;second\""), none,
    "", none⟩,
  ⟨"default_fault", r#"events = []
def note(x):
    events.append(x)
    return x
def fail(): return [][0]
def f(x = note(1), y = fail(), *, z = note(2)): return note(3)
out = f()
"#, "shared", none, (some "[1]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"implicit_none", r#"def noop(): pass;
def empty(): return
out = (noop(), empty())
"#, "shared", (some "(None, None)"), none,
    "", none⟩,
  ⟨"nested_default_fault", r#"events = []
def fail():
    events.append(2)
    return [][0]
def outer():
    events.append(1)
    def child(x = fail()): return x
    events.append(3)
out = outer()
"#, "shared", none, (some "[1, 2]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"prior_inline", r#"def outer():
    def inner(): return 4
    return inner()
out = outer()
"#, "shared", (some "4"), none,
    "", none⟩,
  ⟨"ordered_defaults", r#"events = []
def note(x):
    events.append(x)
    return x
def f(x = note(1), *, y = note(2)): return (x, ";", y); # trailing
out = f()
"#, "shared", (some "(1, \";\", 2)"), (some "[1, 2]"),
    "", none⟩,
  ⟨"for_inline", r#"def f():
    for x in [4]: return x
out = f()
"#, "shared", (some "4"), none,
    "", none⟩,
  ⟨"if_inline", r#"def f():
    if True: return 4
out = f()
"#, "shared", (some "4"), none,
    "", none⟩,
  ⟨"header_semis", r#"events = []
def note(x):
    events.append(x)
    return x
def f(x = note("é;1"), *, y = note("b;2")): return (x, y); # trailing
out = f()
"#, "wider", (some "(\"é;1\", \"b;2\")"), (some "[\"é;1\", \"b;2\"]"),
    "", (some (.unsupported .callArguments))⟩,
  ⟨"lambda", r#"def outer():
    return lambda x: x
out = outer()(4)
"#, "shared", (some "4"), none,
    "", none⟩,
  ⟨"multiple", r#"events = []
def f(): events.append(1); return 4
out = f()
"#, "shared", (some "4"), (some "[1]"),
    "", none⟩,
  ⟨"compound", r#"def f(): if True: pass
"#, "invalid", none, none,
    "got if, want primary expression", (some (.unsupported .inlineSuite))⟩,
  ⟨"compound_after_separator", r#"x = 1; def f(): pass
"#, "invalid", none, none,
    "got def, want primary expression", (some (.expected "a simple statement"))⟩,
  ⟨"double_separator", r#"def f(): pass;;
"#, "invalid", none, none,
    "got ';', want primary expression", (some (.unsupported .inlineSuite))⟩,
  ⟨"no_separator", r#"def f(): pass out = 4
"#, "invalid", none, none,
    "got identifier, want newline", (some (.expected "end of line after an inline definition body"))⟩,
  ⟨"indent_after", r#"def f(): pass
    out = 4
"#, "invalid", none, none,
    "got indent, want primary expression", (some (.unexpectedIndent))⟩,
  ⟨"missing", r#"def f():
pass
"#, "invalid", none, none,
    "got pass, want indent", (some (.expectedIndentedSuite))⟩,
  ⟨"load_inside", r#"def f(): load("a.star", "x")
"#, "invalid", none, none,
    "load statement within a function", (some (.loadInFunction))⟩,
  ]

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (fixture : Fixture) : Bool := Id.run do
  if let some expected := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == expected
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let (state, expected) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, fixture.goError.isEmpty)
    | .error (.runtime (.indexRange 0 0)) state => (state, !fixture.goError.isEmpty)
    | .error _ state => (state, false)
  let lookup := { state with slots := (enter resolved.source caller).slots }
  let functions := state.heap.foldl (fun n cell => match cell.contents with | .function _ => n + 1 | _ => n) 0
  return expected && state.iterators == caller.iterators && (state.slots (fileSlot "child")).isNone &&
    render lookup "events" == fixture.events && render lookup "out" == fixture.result &&
    (fixture.goError.isEmpty || (functions == 2 && (render lookup "f").isNone))

#guard fixtures.all check

-- Checked heap and source positions, independent of Go's private representation.
#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "capture") | return false
  let .ok (.ok published state) := runUtf8 fixture.source.toUTF8 | return false
  let some (.function addr) := published.exports.lookup "f" | return false
  let some ⟨.function child, true⟩ := state.heap[addr]? | return false
  let some x := child.captures.find? (·.binding == ⟨.local, "x"⟩) | return false
  return x.localCell && state.heap[x.address]? == some ⟨.binding (some (.scalar (.int 9))), true⟩ &&
    child.defaults == [(⟨.local, "y"⟩, .scalar (.int 5))])

#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "crlf") | return false
  let .ok [⟨span, .define fn⟩, next] := parseFileUtf8 fixture.source.toUTF8 | return false
  let [stmt] := fn.body | return false
  return span == fn.span && span.start == ⟨0, 1, 1⟩ && span.stop == ⟨36, 1, 37⟩ &&
    stmt.span == ⟨⟨15, 1, 16⟩, ⟨36, 1, 37⟩⟩ && next.span.start.line == 2)

#guard (match Frontend.parseFunction "def f(): pass" with
  | .error diagnostic => diagnostic.kind == .unsupported .inlineSuite
  | .ok _ => false)

end Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
