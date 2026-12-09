module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.InlineControlChecks

open Lists Functions Modules

-- `corpus_keys` preserves dict.star:128–132, with a standalone observing call.
def fixtures : List InlineDefinitionChecks.Fixture := [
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
  ⟨"corpus_keys", r#"x14 = {1:2, 3:4}
def keys(dict):
  keys = []
  for k in dict: keys.append(k)
  return keys
out = keys(x14)
"#, "shared", (some "[1, 3]"), none,
    "", none⟩,
  ⟨"arm_order", r#"events = []
def mark(n, v):
    events.append(n)
    return v
def f():
    if mark(1, False) and mark(9, True): events.append(8); return 8
    elif mark(2, True) or mark(9, False):
        events.append(3)
        return 4
    elif mark(9, True): return 9
    else: return 7
out = f()
"#, "shared", (some "4"), (some "[1, 2, 3]"),
    "", none⟩,
  ⟨"indented_first", r#"events = []
def f(x):
    if x:
        events.append(1)
        return 1
    elif x == 2: return 2
    else: events.append(3); return 3;
out = (f(True), f(False))
"#, "shared", (some "(1, 3)"), (some "[1, 3]"),
    "", none⟩,
  ⟨"alignment", r#"def f(outer, inner):
    if outer:
        if inner: return 1
        else: return 2
    elif inner: return 3
    else:
        return 4
out = (f(True, True), f(True, False), f(False, True), f(False, False))
"#, "shared", (some "(1, 2, 3, 4)"), none,
    "", none⟩,
  ⟨"arm_fault", r#"events = []
def f():
    if False: events.append(9); return 9
    else: events.append(1); [][0]; events.append(2)
    events.append(3)
out = f()
"#, "shared", none, (some "[1]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"guard_fault", r#"events = []
def bad(): events.append(2); return [][0]
def f():
    if False: events.append(1)
    elif bad(): events.append(9)
    else: events.append(3)
out = f()
"#, "shared", none, (some "[2]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"guard_no_arm", r#"events = []
def f(x):
    if x: return [][0]
    events.append(2)
    return 3
out = f(False)
"#, "shared", (some "3"), (some "[2]"),
    "", none⟩,
  ⟨"loop_break_continue", r#"events = []
def f():
    for x in [1, 2, 3, 4]:
        if x == 1: continue; events.append(9)
        if x == 3: break; events.append(9)
        events.append(x)
    for x in [5, 6]: events.append(x); break; events.append(9);
    return 7
out = f()
"#, "shared", (some "7"), (some "[2, 5]"),
    "", none⟩,
  ⟨"loop_return", r#"events = []
def f():
    for x in [1, 2]: events.append(x); return x
    events.append(9)
out = f()
"#, "shared", (some "1"), (some "[1]"),
    "", none⟩,
  ⟨"loop_fault", r#"events = []
xs = [1, 2]
def f():
    for x in xs: events.append(x); xs.append(3); events.append(9)
    return 4
out = f()
"#, "shared", none, (some "[1]"),
    "append: cannot append to list during iteration", none⟩,
  ⟨"loop_iter_fault", r#"events = []
def bad(): events.append(1); return [][0]
def f():
    for x in bad(): events.append(x); return x
out = f()
"#, "shared", none, (some "[1]"),
    "index 0 out of range: empty list", none⟩,
  ⟨"loop_empty", r#"events = []
def f():
    for x in []: events.append(9); return x
    return 5
out = f()
"#, "shared", (some "5"), (some "[]"),
    "", none⟩,
  ⟨"logical_crlf", "def f():\r\n    if (False or\r\n        True): x = \"a;b\"; return x; # keep layout\r\n    else: return \"bad\"\r\nout = f()\r\n", "shared", (some "\"a;b\""), none,
    "", none⟩,
  ⟨"same_line_else", r#"def f():
    if True: pass; else: pass
"#, "invalid", none, none,
    "got else, want primary expression", (some (.unsupported .inlineSuite))⟩,
  ⟨"empty_segment", r#"def f():
    if True: pass;;
"#, "invalid", none, none,
    "got ';', want primary expression", (some (.unsupported .inlineSuite))⟩,
  ⟨"bad_suffix", r#"def f():
    if True: pass pass
"#, "invalid", none, none,
    "got pass, want newline", (some (.expected "end of line after an inline definition body"))⟩,
  ⟨"wrong_alignment", r#"def f():
    if True: pass
        else: pass
"#, "invalid", none, none,
    "got indent, want primary expression", (some (.unexpectedIndent))⟩,
  ⟨"missing_indent", r#"def f():
    if True:
    pass
"#, "invalid", none, none,
    "got pass, want indent", (some (.expectedIndentedSuite))⟩,
  ⟨"compound_branch", r#"def f():
    if True: pass; for x in []: pass
"#, "invalid", none, none,
    "got for, want primary expression", (some (.unsupported .inlineSuite))⟩,
  ⟨"compound_loop", r#"def f():
    for x in []: pass; if True: pass
"#, "invalid", none, none,
    "got if, want primary expression", (some (.unsupported .inlineSuite))⟩,
  ⟨"loop_else", r#"def f():
    for x in []: pass
    else: pass
"#, "invalid", none, none,
    "got else, want primary expression", (some (.expected "an expression"))⟩,
  ⟨"break_outside", r#"def f():
    if False: break
"#, "invalid", none, none,
    "break not in a loop", none⟩,
  ⟨"module_if", r#"if True: out = 1
"#, "invalid", none, none,
    "if statement not within a function", (some (.topLevelIf))⟩,
  ⟨"module_for", r#"for x in [1]: pass
"#, "invalid", none, none,
    "for loop not within a function", (some (.unsupported .compoundStatement))⟩,
  ⟨"lambda", r#"def f():
    if True: return lambda x: x
out = f()(4)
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
  if fixture.name == "break_outside" then
    return match runUtf8 fixture.source.toUTF8 with
      | .error (.validation (.validation (.syntax .breakOutsideLoop))) => true
      | _ => false
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let (state, matched) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, fixture.goError.isEmpty)
    | .error (.runtime (.indexRange 0 0)) state => (state, fixture.goError == "index 0 out of range: empty list")
    | .error (.runtime (.activeIteration address)) state =>
      let lookup := { state with slots := (enter resolved.source caller).slots }
      (state, fixture.name == "loop_fault" &&
        (lookup.bindingValue (globalSlot "xs")).toOption == some (Lists.Value.list address))
    | .error _ state => (state, false)
  let lookup := { state with slots := (enter resolved.source caller).slots }
  return matched && state.iterators == caller.iterators && (state.slots (fileSlot "x")).isNone &&
    render lookup "events" == fixture.events && render lookup "out" == fixture.result &&
    (fixture.goError.isEmpty || (lookup.bindingValue (globalSlot "f")).toOption.isSome) &&
    (fixture.name != "loop_fault" || render lookup "xs" == some "[1, 2]")

#guard fixtures.all check

-- A same-line `else` is a refused compound suffix, not an attached arm.
-- Exact diagnostic spans are a checked-source assertion, not Go parity.
#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "same_line_else") | return false
  let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
  return diagnostic.span == ⟨⟨28, 2, 20⟩, ⟨32, 2, 24⟩⟩)

#guard (Id.run do
  let some fixture := fixtures.find? (·.name == "logical_crlf") | return false
  let .ok [⟨_, .define fn⟩, following] := parseFileUtf8 fixture.source.toUTF8 | return false
  let [⟨branchSpan, .branch test [first, second] [fallback]⟩] := fn.body | return false
  return branchSpan.start == ⟨14, 2, 5⟩ && test.span.start == ⟨17, 2, 8⟩ &&
    first.span.start == ⟨43, 3, 16⟩ && first.span.stop == ⟨52, 3, 25⟩ &&
    second.span.start == ⟨54, 3, 27⟩ && second.span.stop == ⟨62, 3, 35⟩ &&
    fallback.span.stop == branchSpan.stop && branchSpan.stop.line == 4 && following.span.start.line == 5)

#guard (match Frontend.parseFunction "def f():\n    if True: pass\n" with
  | .error diagnostic => diagnostic.kind == .unsupported .inlineSuite
  | .ok _ => false)

#guard (match runUtf8 "def f(): break".toUTF8 with
  | .error (.frontend diagnostic) => diagnostic.kind == .unsupported .functionControl
  | _ => false)

end Silmaril.Languages.Starlark.Frontend.Module.InlineControlChecks
