module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.StringHash.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.StringHashChecks

open Lists Functions Modules

-- The pinned `string.star:169` comprehension is unchanged in both corpus
-- rows. The full row retains the pinned NUL literal.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"arity_before_type", r#"events = []
def mark(n, value):
    events.append(n)
    return value
out = hash(mark(1, 7), mark(2, "a"))
"#,
    "shared", none, some "[1, 2]", "hash: got 2 arguments, want 1", none⟩, some (.builtinArity .hash 1 1 2)⟩,
  ⟨⟨"arity_zero", r#"out = hash()
"#,
    "shared", none, none, "hash: got 0 arguments, want 1", none⟩, some (.builtinArity .hash 1 1 0)⟩,
  ⟨⟨"bound", r#"out = sorted(["😀", "Aa", "hello", ""], key=hash)
"#,
    "shared", some "[\"\", \"Aa\", \"😀\", \"hello\"]", none, "", none⟩, none⟩,
  ⟨⟨"byte_type", r#"out = hash(b"abc")
"#,
    "shared", some "440920331", none, "", none⟩, none⟩,
  ⟨⟨"collision", r#"out = (hash("Aa") == hash("BB"), {"Aa": 1, "BB": 2}, hash("é"[0]) == hash("é"[1]))
"#,
    "shared", some "(True, {\"Aa\": 1, \"BB\": 2}, True)", none, "", none⟩, none⟩,
  ⟨⟨"hash_basic", r#"out = (hash("abc"), hash("é😿"), hash("é"[:1]))
"#,
    "shared", some "(96354, 135798, 65533)", none, "", none⟩, none⟩,
  ⟨⟨"hash_corpus_body", r#"wanthash = {"": 0, "hello": 99162322, "world": 113318802, "Hello, 世界!": 417292677}
gothash = {s: hash(s) for s in wanthash}
out = gothash
"#,
    "shared", some "{\"\": 0, \"hello\": 99162322, \"world\": 113318802, \"Hello, 世界!\": 417292677}", none, "", none⟩, none⟩,
  ⟨⟨"hash_corpus_full", r#"wanthash = {
    "": 0,
    "\0" * 100: 0,
    "hello": 99162322,
    "world": 113318802,
    "Hello, 世界!": 417292677,
}
gothash = {s: hash(s) for s in wanthash}
out = gothash
"#,
    "shared", some "{\"\": 0, \"\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\\x00\": 0, \"hello\": 99162322, \"world\": 113318802, \"Hello, 世界!\": 417292677}", none, "", none⟩, none⟩,
  ⟨⟨"hash_non_bmp", r#"out = (hash("😀"),hash("x😀z"),hash("Hello, 世界!"))
"#,
    "shared", some "(128512, 4099314, 417292677)", none, "", none⟩, none⟩,
  ⟨⟨"invalid", r#"out = hash(x=3, "a")
"#,
    "invalid", none, none, "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩, none⟩,
  ⟨⟨"keyword_before_arity", r#"events = []
def mark(n, value):
    events.append(n)
    return value
out = hash(mark(1, 7), mark(2, "a"), sep=mark(3, 9))
"#,
    "shared", none, some "[1, 2, 3]", "hash: unexpected keyword arguments", none⟩, some (.builtinKeyword .hash "sep")⟩,
  ⟨⟨"malformed", r#"wire = "😿"[:3] + "�" + "é"[0] + "x" + "é"[1]
out = (hash(wire), hash("��"), hash("�"), hash("é"[0] + "é"[1]), hash("é"))
"#,
    "shared", some "(-8051710, 2097056, 65533, 233, 233)", none, "", none⟩, none⟩,
  ⟨⟨"nontext", r#"events = []
def mark():
    events.append(1)
    return 7
out = hash(mark())
"#,
    "shared", none, some "[1]", "hash: got int, want string or bytes", none⟩, some (.builtinType .hash (.scalar (.int 7)))⟩,
  ⟨⟨"nul", r#"zero = "%c" % 0
out = (hash(zero * 100), hash("a" + zero), hash(zero + "a"))
"#,
    "shared", some "(0, 3007, 97)", none, "", none⟩, none⟩,
  ⟨⟨"operand_fault", r#"events = []
def mark(n):
    events.append(n)
    return "x"
out = hash(mark(1), 1 // 0, z=mark(2))
"#,
    "shared", none, some "[1]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"outer", r#"src = ["é"]
events = []
def run():
    for a in src:
        for b in src:
            events.append(hash(a))
            src.append("!")
out = run()
"#,
    "shared", none, some "[233]", "append: cannot append to list during iteration", none⟩, none⟩,
  ⟨⟨"spread_counted", r#"out = hash(*["abc"])
"#,
    "shared", some "96354", none, "", none⟩, none⟩,
  ⟨⟨"view", r#"out = hash("x".codepoints())
"#,
    "shared", none, none, "hash: got string.codepoints, want string or bytes", none⟩, some (.builtinType .hash (.stringCodepoints false #[120]))⟩,
  ⟨⟨"wrap", r#"out = (hash("polygenelubricants"), hash("zzzzzz"), hash("😿" * 32), hash("z" * 300))
"#,
    "shared", some "(-2147483648, -685785664, 1290026496, 288833408)", none, "", none⟩, none⟩]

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
  let matched := match fixture.name, error with
    | "outer", some (.runtime (.activeIteration address)) =>
      (reached.bindingValue (globalSlot "src")).toOption == some (.list address) &&
        render reached "src" == some "[\"é\"]"
    | _, _ => decide (error = expected.map Modules.Error.runtime)
  return matched && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events &&
    render reached "out" == fixture.result

private def binaryControls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"binary_words", r#"out = (hash(b""), hash(b"a"), hash(b"ab"), hash(b"abc"), hash("abc"))
"#, "shared", some "(2166136261, 3826002220, 1294271946, 440920331, 96354)", none, "", none⟩, none⟩,
  ⟨⟨"unsigned_edges", r#"out = (hash(b"\x02\xb5\x1d\x8e\xbb"), hash(b"\x02\x57\x96\xdf\x4d"), hash(b"\x02\x29\xf7\xdf\x07"))
"#, "shared", some "(0, 2147483648, 4294967295)", none, "", none⟩, none⟩,
  ⟨⟨"binary_operand", r#"events = []
def mark(): events.append(1); return b"\xc3"
out = hash(*[mark()])
"#, "shared", some "1175138418", some "[1]", "", none⟩, none⟩,
  ⟨⟨"binary_keyword_refusal", r#"events = []
def mark(n): events.append(n); return b"a"
out = hash(mark(1), mark(2), k=mark(3))
"#, "shared", none, some "[1, 2, 3]", "hash: unexpected keyword arguments", none⟩,
    some (.builtinKeyword .hash "k")⟩]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
#guard (controls ++ binaryControls).all check

end Silmaril.Languages.Starlark.Frontend.Module.StringHashChecks
