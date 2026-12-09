module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.InlineSequenceChecks

open Lists Functions Modules

-- `multiple` is the unchanged wider-Go fixture from the singleton slice.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"multiple", r#"events = []
def f(): events.append(1); return 4
out = f()
"#, "shared", (some "4"), (some "[1]"),
    "", none⟩,
  ⟨"early_return", r#"events = []
def f(): events.append(1); return 4; events.append(9)
out = f(); after = 2
"#, "shared", (some "4"), (some "[1]"),
    "", none⟩,
  ⟨"steps", r#"events = []
def note(x):
    events.append(x)
    return x
def f(x = note(0), *, y = note(1)): v = note(x + y); v += note(2); return v;
out = f()
"#, "shared", (some "3"), (some "[0, 1, 1, 2]"),
    "", none⟩,
  ⟨"live_capture", r#"events = []
def outer(x):
    def child(y = x): events.append(y); z = x; return (z, y); # preserve old default
    x = 9
    return child
f = outer(5)
out = f()
"#, "shared", (some "(9, 5)"), (some "[5]"),
    "", none⟩,
  ⟨"fault", r#"events = []
def fault(): events.append(1); [][0]; events.append(9); return 4
out = fault()
"#, "shared", none, (some "[1]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"default_fault", r#"events = []
def note(x):
    events.append(x)
    return x
def fail(): return [][0]
def f(x = note(1), y = fail()): events.append(9); return x
out = f()
"#, "shared", none, (some "[1]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"nested_default_fault", r#"events = []
def fail(): events.append(2); return [][0]
def outer():
    events.append(1)
    def child(z = fail()): events.append(9); return z
    events.append(3)
out = outer()
"#, "shared", none, (some "[1, 2]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"logical_line", "def f(x): vals = (x +\r\n    3, \"a;b\"); return vals; # comment\r\nout = f(7)\r\n", "shared", (some "(10, \"a;b\")"), none,
    "", none⟩,
  ⟨"no_newline", "def outer():\n    def inner(): pass; return 4;\n    return inner();", "shared", none, none,
    "", none⟩,
  ⟨"annex", r#"def f(): pass; return; pass;
out = f()
"#, "shared", (some "None"), none,
    "", none⟩,
  ⟨"leading", r#"def f(): ; pass
"#, "invalid", none, none,
    "got ';', want primary expression", (some (.expected "an expression"))⟩,
  ⟨"double", r#"def f(): pass;;
"#, "invalid", none, none,
    "got ';', want primary expression", (some (.unsupported .inlineSuite))⟩,
  ⟨"no_separator", r#"def f(): pass; return 2 pass
"#, "invalid", none, none,
    "got pass, want newline", (some (.expected "end of line after an inline definition body"))⟩,
  ⟨"compound", r#"def f(): pass; if True: pass
"#, "invalid", none, none,
    "got if, want primary expression", (some (.unsupported .inlineSuite))⟩,
  ⟨"def_after", r#"def f(): pass; def g(): pass
"#, "invalid", none, none,
    "got def, want primary expression", (some (.unsupported .inlineSuite))⟩,
  ⟨"no_absorb_indent", r#"def f(): pass; return 4;
    z = 5
"#, "invalid", none, none,
    "got indent, want primary expression", (some (.unexpectedIndent))⟩,
  ⟨"load_inside", r#"def f(): pass; load("m.star", "x")
"#, "invalid", none, none,
    "load statement within a function", (some (.loadInFunction))⟩,
  ⟨"nested_semicolon", r#"def f(): x = (1; 2); return x
"#, "invalid", none, none,
    "got ';', want ')'", (some (.expected "')'"))⟩,
  ⟨"lambda", r#"def f(): pass; return lambda x: x
out = f()(4)
"#, "shared", (some "4"), none,
    "", none⟩,
  ⟨"if_inline", r#"def f():
    if True: return 4
out = f()
"#, "shared", (some "4"), none,
    "", none⟩,
  ⟨"for_inline", r#"def f():
    for x in [4]: return x
out = f()
"#, "shared", (some "4"), none,
    "", none⟩,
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
  let functions := state.heap.foldl (fun n cell => match cell.contents with | .function _ => n + 1 | _ => n) 0
  return matched && state.iterators == caller.iterators && (state.slots (fileSlot "child")).isNone &&
    render lookup "events" == fixture.events && render lookup "out" == fixture.result &&
    (fixture.name != "early_return" || render lookup "after" == some "2") &&
    (fixture.name != "fault" || functions == 1) &&
    (!(fixture.name == "default_fault" || fixture.name == "nested_default_fault") || functions == 2) &&
    (fixture.name != "default_fault" || (lookup.bindingValue (globalSlot "f")).toOption.isNone)

#guard fixtures.all check

-- The byte positions cover the continued expression and the next located
-- statement separately, excluding both separators and the trailing comment.
#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "logical_line") | return false
  let .ok [⟨span, .define fn⟩, following] := parseFileUtf8 fixture.source.toUTF8 | return false
  let [first, second] := fn.body | return false
  return span == fn.span && span.start == ⟨0, 1, 1⟩ && span.stop == ⟨49, 2, 27⟩ &&
    first.span == ⟨⟨10, 1, 11⟩, ⟨36, 2, 14⟩⟩ &&
    second.span == ⟨⟨38, 2, 16⟩, ⟨49, 2, 27⟩⟩ && following.span.start.line == 3)

-- The inline child is an ordinary closure with live and saved values in
-- distinct locations; these are checked heap facts, not Go observations.
#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "live_capture") | return false
  let .ok (.ok published state) := runUtf8 fixture.source.toUTF8 | return false
  let some (.function address) := published.exports.lookup "f" | return false
  let some ⟨.function child, true⟩ := state.heap[address]? | return false
  let some x := child.captures.find? (·.binding == ⟨.local, "x"⟩) | return false
  return x.localCell && state.heap[x.address]? == some ⟨.binding (some (.scalar (.int 9))), true⟩ &&
    child.defaults == [(⟨.local, "y"⟩, .scalar (.int 5))])

-- Token-derived fuel handles longer suites without a distinct dialect limit.
#guard (Id.run do
  let source := "def f(): " ++ String.join (List.replicate 80 "pass; ") ++ "return 4;"
  let .ok [⟨_, .define fn⟩] := parseFileUtf8 source.toUTF8 | return false
  return fn.body.length == 81)

end Silmaril.Languages.Starlark.Frontend.Module.InlineSequenceChecks
