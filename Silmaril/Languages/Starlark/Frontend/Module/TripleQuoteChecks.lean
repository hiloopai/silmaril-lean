module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.TripleQuoteChecks

open Lists Functions Modules

-- Pinned fragments: float.star:476–501 (operand of set), json.star:176–182,
-- 186–192 (expected text operands), and paths.star:15–20,30–44,46–65,67–76.
def fixtures : List InlineDefinitionChecks.Fixture := [
  ⟨"bad_closed_escape", "out = \"\"\"\\z\r\né\"\"\"\n",
    "invalid", none, none, "invalid escape sequence \\z", some (.invalidQuotedEscape (.unknown 'z'))⟩,
  ⟨"byte_index", r#"out = (repr("""😿"""[0]), list("""😿
""".elem_ords()))
"#,
    "shared", some "(\"\\\"\\\\xf0\\\"\", [240, 159, 152, 191, 10])", none, "", none⟩,
  ⟨"bytes_triple", r#"out = b"""\x80
"""
"#,
    "wider", some "b\"\\x80\\n\"", none, "", none⟩,
  ⟨"close_leaves_extra_quote", r#"out = """first""""
"#,
    "invalid", none, none, "unexpected newline in string", some (.unterminatedQuote)⟩,
  ⟨"cooked_lines", "out = (\"\"\"é\r\n # a\r]\\\r\nZ\\0\x00\"\"\", 7)\n",
    "shared", some "(\"é\\n # a\\n]Z\\x00\\x00\", 7)", none, "", none⟩,
  ⟨"empty_and_single", r#"out = ("""""", '''''', "", '"')
"#,
    "shared", some "(\"\", \"\", \"\", \"\\\"\")", none, "", none⟩,
  ⟨"float_splitlines", r#"out = """
int + int = int
int + float = float
float + int = float
float + float = float
int - int = int
int - float = float
float - int = float
float - float = float
int * int = int
int * float = float
float * int = float
float * float = float
int / int = float
int / float = float
float / int = float
float / float = float
int // int = int
int // float = float
float // int = float
float // float = float
int % int = int
int % float = float
float % int = float
float % float = float
"""[1:].splitlines()
"#,
    "shared", some "[\"int + int = int\", \"int + float = float\", \"float + int = float\", \"float + float = float\", \"int - int = int\", \"int - float = float\", \"float - int = float\", \"float - float = float\", \"int * int = int\", \"int * float = float\", \"float * int = float\", \"float * float = float\", \"int / int = float\", \"int / float = float\", \"float / int = float\", \"float / float = float\", \"int // int = int\", \"int // float = float\", \"float // int = float\", \"float // float = float\", \"int % int = int\", \"int % float = float\", \"float % int = float\", \"float % float = float\"]", none, "", none⟩,
  ⟨"high_hex", r#"out = "\x80"
"#,
    "invalid", none, none, "non-ASCII hex escape \\x80 (use \\u0080 for the UTF-8 encoding of U+0080)", some (.invalidQuotedEscape (.nonAsciiHex 128))⟩,
  ⟨"high_octal", r#"out = "\200"
"#,
    "invalid", none, none, "non-ASCII octal escape \\200 (use \\u0080 for the UTF-8 encoding of U+0080)", some (.invalidQuotedEscape (.nonAsciiOctal 128))⟩,
  ⟨"json_indent_expectation", r#"out = '''{
	"x": 1,
	"y": [
		"one",
		"two"
	]
}'''
"#,
    "shared", some "\"{\\n\\t\\\"x\\\": 1,\\n\\t\\\"y\\\": [\\n\\t\\t\\\"one\\\",\\n\\t\\t\\\"two\\\"\\n\\t]\\n}\"", none, "", none⟩,
  ⟨"json_indent_prefixed_expectation", r#"out = '''{
¶–––"x": 1,
¶–––"y": [
¶––––––"one",
¶––––––"two"
¶–––]
¶}'''
"#,
    "shared", some "\"{\\n¶–––\\\"x\\\": 1,\\n¶–––\\\"y\\\": [\\n¶––––––\\\"one\\\",\\n¶––––––\\\"two\\\"\\n¶–––]\\n¶}\"", none, "", none⟩,
  ⟨"layout", r#"def f():
    value = """a
# still value
  ]
"""; return (value, 3)
out = f()
"#,
    "shared", some "(\"a\\n# still value\\n  ]\\n\", 3)", none, "", none⟩,
  ⟨"load_triple", r#"load("""m""", "x")
out = x
"#,
    "wider", none, none, "load not implemented by this application", some (.unsupported .quotedLiteral)⟩,
  ⟨"paths_absolute", r#"def _is_absolute(path):
    """Returns `True` if `path` is an absolute path.

    Args:
      path: A path (which is a string).

    Returns:
      `True` if `path` is an absolute path.
    """
    return path.startswith("/") or (len(path) > 2 and path[1] == ":")

out = (_is_absolute("/bin"), _is_absolute("C:/x"), _is_absolute("a/b"))
"#,
    "shared", some "(True, True, False)", none, "", none⟩,
  ⟨"paths_basename", r#"def _basename(p):
    """Returns the basename (i.e., the file portion) of a path.

    Note that if `p` ends with a slash, this function returns an empty string.
    This matches the behavior of Python's `os.path.basename`, but differs from
    the Unix `basename` command (which would return the path segment preceding
    the final slash).

    Args:
      p: The path whose basename should be returned.

    Returns:
      The basename of the path, which includes the extension.
    """
    return p.rpartition("/")[-1]

out = _basename("a/b/")
"#,
    "shared", some "\"\"", none, "", none⟩,
  ⟨"paths_dirname", r#"def _dirname(p):
    """Returns the dirname of a path.

    The dirname is the portion of `p` up to but not including the file portion
    (i.e., the basename). Any slashes immediately preceding the basename are not
    included, unless omitting them would make the dirname empty.

    Args:
      p: The path whose dirname should be returned.

    Returns:
      The dirname of the path.
    """
    prefix, sep, _ = p.rpartition("/")
    if not prefix:
        return sep
    else:
        # If there are multiple consecutive slashes, strip them all out as Python's
        # os.path.dirname does.
        return prefix.rstrip("/")

out = _dirname("a//b")
"#,
    "shared", some "\"a\"", none, "", none⟩,
  ⟨"paths_doc", r#"out = """Skylib module containing file path manipulation functions.

NOTE: The functions in this module currently only support paths with Unix-style
path separators (forward slash, "/"); they do not handle Windows-style paths
with backslash separators or drive letters.
"""
"#,
    "shared", some "\"Skylib module containing file path manipulation functions.\\n\\nNOTE: The functions in this module currently only support paths with Unix-style\\npath separators (forward slash, \\\"/\\\"); they do not handle Windows-style paths\\nwith backslash separators or drive letters.\\n\"", none, "", none⟩,
  ⟨"quote_runs", r#"out = ("""one"q""two\"""literal""", r'''a\'''b''')
"#,
    "shared", some "(\"one\\\"q\\\"\\\"two\\\"\\\"\\\"literal\", \"a\\\\'''b\")", none, "", none⟩,
  ⟨"raw_bytes_triple", r#"out = rb'''\z
'''
"#,
    "wider", some "b\"\\\\z\\n\"", none, "", none⟩,
  ⟨"raw_lines", "out = (r\"\"\"é\r\n# a\r]\\\r\nZ\\q\\0\x00\"\"\", 7)\n",
    "shared", some "(\"é\\n# a\\n]\\\\\\nZ\\\\q\\\\0\\x00\", 7)", none, "", none⟩,
  ⟨"short_closed_hex", r#"out = '''a
\x1'''
"#,
    "invalid", none, none, "truncated escape sequence \\x1", some (.invalidQuotedEscape (.shortDigits .hex))⟩,
  ⟨"unclosed_bad_escape", r#"out = """\z
é
"#,
    "invalid", none, none, "unexpected EOF in string", some (.unterminatedQuote)⟩,
  ⟨"unclosed_raw_slash", r#"out = r'''\z
\"#,
    "invalid", none, none, "unexpected EOF in string", some (.unterminatedQuote)⟩]

private def faultSpans : List (String × Span) := [
  ("bad_closed_escape", ⟨⟨6, 1, 7⟩, ⟨18, 2, 5⟩⟩),
  ("close_leaves_extra_quote", ⟨⟨17, 1, 18⟩, ⟨18, 1, 19⟩⟩),
  ("high_hex", ⟨⟨6, 1, 7⟩, ⟨12, 1, 13⟩⟩),
  ("high_octal", ⟨⟨6, 1, 7⟩, ⟨12, 1, 13⟩⟩),
  ("short_closed_hex", ⟨⟨6, 1, 7⟩, ⟨17, 2, 7⟩⟩),
  ("unclosed_bad_escape", ⟨⟨6, 1, 7⟩, ⟨15, 3, 1⟩⟩),
  ("unclosed_raw_slash", ⟨⟨6, 1, 7⟩, ⟨14, 2, 2⟩⟩)]

private def render (state : State) (name : String) : Option String := do
  let value ← (state.bindingValue (globalSlot name)).toOption
  let rendered ← (Builtins.stringRenderIn state.heap .repr value).toOption
  String.fromUTF8? ⟨← rendered.stringBytes?⟩

private def check (fixture : InlineDefinitionChecks.Fixture) : Bool := Id.run do
  -- The old wider controls now have literal values, not a repr profile.
  let binary : Option (Array UInt8) := match fixture.name with
    | "bytes_triple" => some #[128, 10]
    | "raw_bytes_triple" => some #[92, 122, 10]
    | _ => none
  if let some kind := fixture.rejected then
    let .error (.frontend diagnostic) := runUtf8 fixture.source.toUTF8 | return false
    return diagnostic.kind == kind && (faultSpans.lookup fixture.name).all (· == diagnostic.span)
  let .ok parsed := parseUtf8 fixture.source.toUTF8 | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91, 91] }
  let .ok _ state := initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let reached := { state with slots := (enter resolved.source caller).slots }
  let outOK := match binary with
    | none => render reached "out" == fixture.result
    | some payload =>
      (reached.bindingValue (globalSlot "out")).toOption == some (.bytes payload) &&
        (render reached "out").isNone
  return outOK && render reached "events" == fixture.events &&
    state.iterators == caller.iterators

#guard fixtures.all check

-- Original offsets include the CRLF and multibyte scalar; the semicolon
-- belongs to the closing physical line, not to the body.
#guard match lex "v = r\"\"\"é\r\n\x00\\\rZ\"\"\"; x = 3\n" with
  | .ok (_ :: _ :: literal :: separator :: _) =>
    literal == ⟨.decodedString "é\n\x00\\\nZ", ⟨⟨4, 1, 5⟩, ⟨19, 3, 5⟩⟩⟩ &&
      separator == ⟨.symbol ";", ⟨⟨19, 3, 5⟩, ⟨20, 3, 6⟩⟩⟩
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.TripleQuoteChecks
