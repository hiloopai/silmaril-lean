module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Zip.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.CodepointZipChecks

open Lists Functions Modules

-- Counted calls extracted from builtins.star:162–164; mixed calls are custom witnesses.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"cap_end_left", r#"rows = zip(("😿" * 1024).codepoint_ords(), range(1040))
out = (len(rows), rows[0], rows[-1])
"#,
    "shared", some "(1024, (128575, 0), (128575, 1023))", none, "", none⟩, none⟩,
  ⟨⟨"cap_end_right", r#"rows = zip(("😿" * 1025).codepoint_ords(), range(1024))
out = (len(rows), rows[0], rows[-1])
"#,
    "shared", some "(1024, (128575, 0), (128575, 1023))", none, "", none⟩, none⟩,
  ⟨⟨"cap_invalid_late", r#"events = []
def mark(n, x):
    events.append(n)
    return x
out = zip(mark(1, ("😿" * 1025).codepoints()), mark(2, range(1025)), mark(3, True))
"#,
    "shared", none, some "[1, 2, 3]", "zip: argument #3 is not iterable: bool", none⟩, some (.zipIterable 3 (.scalar (.bool true)))⟩,
  ⟨⟨"cap_live", r#"events = []
def source():
    events.append(1)
    return ("😿" * 1025).codepoint_ords()
rows = zip(source(), range(1025))
out = (len(rows), rows[-1])
"#,
    "wider", some "(1025, (128575, 1024))", some "[1]", "", none⟩, some (.zipSequentialLimit 1024)⟩,
  ⟨⟨"empty_after_long", r#"out = zip(("😿" * 1025).codepoints(), [])
"#,
    "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"fresh", r#"view = "é".codepoints()
a = zip(view, range(3))
b = zip(view, range(3))
a.append(("!", 4))
out = (a, b)
"#,
    "shared", some "([(\"é\", 0), (\"!\", 4)], [(\"é\", 0)])", none, "", none⟩, none⟩,
  ⟨⟨"guard_after", r#"xs = [0]
y = zip(xs, "é".codepoints(), xs)
xs.append(1)
out = (y, xs)
"#,
    "shared", some "([(0, \"é\", 0)], [0, 1])", none, "", none⟩, none⟩,
  ⟨⟨"invalid", r#"out = zip(key=1, "é".codepoints())
"#,
    "invalid", none, none, "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩, none⟩,
  ⟨⟨"keyword_first", r#"events = []
def mark(n, x):
    events.append(n)
    return x
out = zip(mark(1, "é".codepoints()), mark(2, False), extra=mark(3, None))
"#,
    "shared", none, some "[1, 2, 3]", "zip does not accept keyword arguments", none⟩, some (.builtinKeyword .zip "extra")⟩,
  ⟨⟨"known_aliases", r#"x = []
xs = [x, x]
rows = zip("éab".codepoint_ords(), xs, xs)
x.append(3)
out = rows
"#,
    "shared", some "[(233, [3], [3]), (97, [3], [3])]", none, "", none⟩, none⟩,
  ⟨⟨"late_read_guard", r#"xs = [0]
out = zip(xs, "é".codepoints(), [], None)
"#,
    "shared", none, none, "zip: argument #4 is not iterable: NoneType", none⟩, some (.zipIterable 4 (.scalar .none))⟩,
  ⟨⟨"left_end", r#"out = zip("a".codepoints(), ("😿"[:2] + "b").codepoint_ords(), range(3))
"#,
    "shared", some "[(\"a\", 65533, 0)]", none, "", none⟩, none⟩,
  ⟨⟨"nested_guard", r#"events = []
xs = [0]
def run():
    for marker in xs:
        rows = zip(("é"[:1] + "a").codepoint_ords(), xs, xs)
        events.append(rows)
        xs.append(1)
    return 0
out = run()
"#,
    "shared", none, some "[[(65533, 0, 0)]]", "append: cannot append to list during iteration", none⟩, none⟩,
  ⟨⟨"operand_fault", r#"events = []
def mark(n, x):
    events.append(n)
    return x
def stop():
    events.append(2)
    return 1 // 0
out = zip(mark(1, "é".codepoints()), stop())
"#,
    "shared", none, some "[1, 2]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"paired_runes", r#"out = zip(("é" + "😿"[:2] + "Z").codepoints(), "😿Йé".codepoint_ords())
"#,
    "shared", some "[(\"é\", 128575), (\"�\", 1049), (\"�\", 233)]", none, "", none⟩, none⟩,
  ⟨⟨"pin_empty", r#"out = zip([])
"#,
    "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"pin_list", r#"out = zip([1, 2, 3])
"#,
    "shared", some "[(1,), (2,), (3,)]", none, "", none⟩, none⟩,
  ⟨⟨"pin_no_columns", r#"out = zip()
"#,
    "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"zip_empty_unknown", r#"out = zip(["a", "b"], "".codepoint_ords(), [1])
"#,
    "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"zip_known_control", r#"out = zip("ab".elems(), [1])
"#,
    "shared", some "[(\"a\", 1)]", none, "", none⟩, none⟩,
  ⟨⟨"zip_mixed", r#"out = zip(("é"[:1] + "ab").codepoints(), [7, 8], "😿ay".codepoint_ords())
"#,
    "shared", some "[(\"�\", 7, 128575), (\"a\", 8, 97)]", none, "", none⟩, none⟩,
  ⟨⟨"zip_validate_late", r#"out = zip([], "é".codepoints(), 3)
"#,
    "shared", none, none, "zip: argument #3 is not iterable: int", none⟩, some (.zipIterable 3 (.scalar (.int 3)))⟩,
  ⟨⟨"zip_zero_left", r#"out = zip([], ("é"[:1] + "a").codepoints())
"#,
    "shared", some "[]", none, "", none⟩, none⟩,
  ⟨⟨"zip_zero_right", r#"out = zip(("é"[:1] + "a").codepoints(), [])
"#,
    "shared", some "[]", none, "", none⟩, none⟩]

def fixtures : List InlineDefinitionChecks.Fixture := controls.map Prod.fst

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (entry : InlineDefinitionChecks.Fixture × Option Lists.Error) : Bool := Id.run do
  let (fixture, expected) := entry
  if let some kind := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == kind
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let scratch := Comprehensions.expressionSlot
  let sentinel : Lists.Value := .scalar (.int 44)
  let caller : State := ({ iterators := [91, 91] } : State).write scratch sentinel
  let (state, error) := match initializeModule resolved.program (fun _ => none) resolved.source caller with
    | .ok _ state => (state, none)
    | .error error state => (state, some error)
  let reached := { state with slots := (enter resolved.source caller).slots }
  let expectedValue := if fixture.category == "wider" then none else fixture.result
  let matched := match fixture.name, error with
    | "nested_guard", some (.runtime (.activeIteration address)) =>
      (reached.bindingValue (globalSlot "xs")).toOption == some (.list address) &&
        render reached "xs" == some "[0]"
    | _, _ => decide (error = expected.map Modules.Error.runtime)
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == expectedValue

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
#guard controls.all check

open Lists.Iteration in
private def checkPartialRows : Bool := Id.run do
  let view := SequentialCursor.runes true ⟨⟨#[195, 97]⟩, 0⟩
  let empty := SequentialCursor.counted (.items [])
  let .short [] (.counted _) [.runes _ untouched] := stepSequentialRow [empty, view] | return false
  let .short [(value, .runes _ advanced)] (.counted _) [.runes _ unread] :=
    stepSequentialRow [view, empty, view] | return false
  let ([], .eof [(last, .runes _ after)] (.counted _) []) := scanSequentialRows 0 [view, empty] | return false
  let ([], .limit [.runes _ frontier, .runes _ other]) := scanSequentialRows 0 [view, view] | return false
  return untouched.offset == 0 && unread.offset == 0 && advanced.offset == 1 && after.offset == 1 &&
    frontier.offset == 0 && other.offset == 0 &&
    value == .scalar (.int 65533) && last == value

private def checkOwnership : Bool := Id.run do
  let state : State := { heap := #[⟨.list [], false⟩, ⟨.list [.scalar (.int 7)], false⟩], iterators := [0, 91, 91] }
  let view : Lists.Value := .stringCodepoints false #[195, 97]
  let operands : List Lists.Value := [.list 0, view, .list 0, .list 1, .list 4]
  let .error (.danglingAddress 4) reached := Builtins.zipAcquire 1 operands state | return false
  let .error (.danglingAddress 4) retired := Builtins.zipAt operands state | return false
  return reached.iterators == [1, 0, 0, 0, 91, 91] && retired.iterators == state.iterators && retired.heap == state.heap

#guard checkPartialRows && checkOwnership

end Silmaril.Languages.Starlark.Frontend.Module.CodepointZipChecks
