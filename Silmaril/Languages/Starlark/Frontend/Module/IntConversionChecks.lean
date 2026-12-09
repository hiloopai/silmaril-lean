module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.IntConversionChecks

open Lists Functions Modules

-- Exact calls from pinned int.star (96–195) and float.star (303–375)
-- in standalone out assignments, with separate boundary and fault probes.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"corpus_auto_negative", "out = int(\"-0o123\", 0)\n",
    "shared", some "-83", none, "", none⟩, none⟩,
  ⟨⟨"corpus_base9", "out = int(\"11\", base = 9)\n",
    "shared", some "10", none, "", none⟩, none⟩,
  ⟨⟨"corpus_big", "out = int(\"100000000000000000000\")\n",
    "shared", some "100000000000000000000", none, "", none⟩, none⟩,
  ⟨⟨"corpus_binary", "out = int(\"0b0101\", 0)\n",
    "shared", some "5", none, "", none⟩, none⟩,
  ⟨⟨"corpus_bool", "out = int(True)\n",
    "shared", some "1", none, "", none⟩, none⟩,
  ⟨⟨"corpus_double_sign", "out = int(\"--4\")\n",
    "shared", none, none, "int: invalid literal with base 10: --4", none⟩, some (.intLiteral 10 (.string "--4"))⟩,
  ⟨⟨"corpus_float_number", "out = int(3.1)\n",
    "shared", some "3", none, "", none⟩, none⟩,
  ⟨⟨"corpus_int", "out = int(3)\n",
    "shared", some "3", none, "", none⟩, none⟩,
  ⟨⟨"corpus_legacy", "out = int(\"0123\", 0)\n",
    "shared", none, none, "int: invalid literal with base 0: 0123", none⟩, some (.intLiteral 0 (.string "0123"))⟩,
  ⟨⟨"corpus_mismatch_valid", "out = int(\"0b0\", 16)\n",
    "shared", some "176", none, "", none⟩, none⟩,
  ⟨⟨"corpus_negative_fraction", "out = int(-99.9)\n",
    "shared", some "-99", none, "", none⟩, none⟩,
  ⟨⟨"corpus_nontext", "out = int(3, base = 10)\n",
    "shared", none, none, "int: can't convert non-string with explicit base", none⟩, some .intExplicitBase⟩,
  ⟨⟨"corpus_sign", "out = int(\"-0123\")\n",
    "shared", some "-123", none, "", none⟩, none⟩,
  ⟨⟨"corpus_signed_boundary", "out = int(1.23e+32)\n",
    "shared", some "123000000000000004979083645550592", none, "", none⟩, none⟩,
  ⟨⟨"corpus_small_fraction", "out = int(-1.23e-32)\n",
    "shared", some "0", none, "", none⟩, none⟩,
  ⟨⟨"corpus_wide_float", "out = int(1e100)\n",
    "shared", some "10000000000000000159028911097599180468360808563945281389781327557747838772170381060813469985856815104", none, "", none⟩, none⟩,
  ⟨⟨"infinity", "out = int(1e308 * 1e308)\n",
    "shared", none, none, "int: cannot convert float infinity to integer", none⟩, some .intInfinity⟩,
  ⟨⟨"labeled_rows", r#"rows = [("core", "0x2a"), ("cache", "0B101"), ("fallback", "-42")]
out = [(name, int(token, 0)) for name, token in rows]
"#,
    "shared", some "[(\"core\", 42), (\"cache\", 5), (\"fallback\", -42)]", none, "", none⟩, none⟩,
  ⟨⟨"missing", "out = int()\n",
    "shared", none, none, "int: missing argument for x", none⟩, some (.missingArguments ["x"])⟩,
  ⟨⟨"missing_before_base", "out = int(base=None)\n",
    "shared", none, none, "int: missing argument for x", none⟩, some (.missingArguments ["x"])⟩,
  ⟨⟨"nan", "out = int((1e308 * 1e308) - (1e308 * 1e308))\n",
    "shared", none, none, "int: cannot convert float NaN to integer", none⟩, some .intNaN⟩,
  ⟨⟨"negative_infinity", "out = int(-1e308 * 1e308)\n",
    "shared", none, none, "int: cannot convert float infinity to integer", none⟩, some .intInfinity⟩,
  ⟨⟨"nontext_before_base", "out = int(True, base=\"wrong\")\n",
    "shared", none, none, "int: can't convert non-string with explicit base", none⟩, some .intExplicitBase⟩,
  ⟨⟨"overflow_base", "out = int(\"1\", 2147483648)\n",
    "shared", none, none, "int: for base, got int, want int", none⟩, some (.intBaseType (.scalar (.int 2147483648)))⟩,
  ⟨⟨"aliases_and_spread", r#"parse = int
def call(int): return int([7])
out = (parse(*["zz"], **{"base": 36}), call(len), sorted(["9", "2", "10"], key=parse))
"#,
    "shared", some "(1295, 1, [\"2\", \"9\", \"10\"])", none, "", none⟩, none⟩,
  ⟨⟨"bad_prefix", "out = int(\"0b\", 0)\n",
    "shared", none, none, "int: invalid literal with base 0: 0b", none⟩, some (.intLiteral 0 (.string "0b"))⟩,
  ⟨⟨"base_before_cutoff", "out = int(\"0\" * 4097, True)\n",
    "shared", none, none, "int: for base, got bool, want int", none⟩, some (.intBaseType (.scalar (.bool true)))⟩,
  ⟨⟨"base_below_word", "out = int(\"!\", -2147483649)\n",
    "shared", none, none, "int: for base, got int, want int", none⟩, some (.intBaseType (.scalar (.int (-2147483649))))⟩,
  ⟨⟨"base_bool", "out = int(\"!\", True)\n",
    "shared", none, none, "int: for base, got bool, want int", none⟩, some (.intBaseType (.scalar (.bool true)))⟩,
  ⟨⟨"base_max", "out = int(\"zZ\", 36)\n",
    "shared", some "1295", none, "", none⟩, none⟩,
  ⟨⟨"base_min_word", "out = int(\"!\", -2147483648)\n",
    "shared", none, none, "int: base must be an integer >= 2 && <= 36", none⟩, some (.intBaseRange (-2147483648))⟩,
  ⟨⟨"base_too_low", "out = int(\"!\", 1)\n",
    "shared", none, none, "int: base must be an integer >= 2 && <= 36", none⟩, some (.intBaseRange 1)⟩,
  ⟨⟨"boundaries", "out = (int(9007199254740993.0), int(9223372036854775807.0), int(-9223372036854775808.0), int(-9223372036854777856.0), int(-0.0), int(5e-324))\n",
    "shared", some "(9007199254740992, 9223372036854775808, -9223372036854775808, -9223372036854777856, 0, 0)", none, "", none⟩, none⟩,
  ⟨⟨"boundary_text", "out = int(\"0\" * 4095 + \"7\")\n",
    "shared", some "7", none, "", none⟩, none⟩,
  ⟨⟨"duplicate", "out = int(\"x\", x=False, base=None)\n",
    "shared", none, none, "int: got multiple values for keyword argument \"x\"", none⟩, some (.multipleArgumentValues "x")⟩,
  ⟨⟨"empty", "out = int(\"\")\n",
    "shared", none, none, "int: invalid literal with base 10: ", none⟩, some (.intLiteral 10 (.string ""))⟩,
  ⟨⟨"explicit_none", "out = int(\"1\", None)\n",
    "shared", none, none, "int: for base, got NoneType, want int", none⟩, some (.intBaseType (.scalar .none))⟩,
  ⟨⟨"extra_first", "out = int(\"x\", 1, None, bogus=2)\n",
    "shared", none, none, "int: got 3 arguments, want at most 2", none⟩, some (.builtinArity .intConvert 1 2 3)⟩,
  ⟨⟨"invalid", "out = int(base=10, \"1\")\n", "invalid", none, none,
    "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩, none⟩,
  ⟨⟨"keyword_order", "out = int(base=16, x=\"0xE\")\n",
    "shared", some "14", none, "", none⟩, none⟩,
  ⟨⟨"list_type", "out = int([1])\n",
    "shared", none, none, "int: cannot convert list to int", none⟩, some (.builtinType .intConvert (.list 1))⟩,
  ⟨⟨"only_sign", "out = int(\"+\")\n",
    "shared", none, none, "int: invalid literal with base 10: +", none⟩, some (.intLiteral 10 (.string "+"))⟩,
  ⟨⟨"operand_effects", r#"events = []
def note(i, x): events.append(i); return x
out = int(note(1, True), base=note(2, None))
"#,
    "shared", none, some "[1, 2]", "int: can't convert non-string with explicit base", none⟩, some .intExplicitBase⟩,
  ⟨⟨"parser_edges", "out = (int(\"0x\", 36), int(\"0b\", 16), int(\"+000\", 0), int(\"-000\", 0), int(\"-0XfF\", 16), int(\"+0O70\", 8), int(\"Z\", 36))\n",
    "shared", some "(33, 11, 0, 0, -255, 56, 35)", none, "", none⟩, none⟩,
  ⟨⟨"prefix_extra_sign", "out = int(\"0x-4\", 16)\n",
    "shared", none, none, "int: invalid literal with base 16: 0x-4", none⟩, some (.intLiteral 16 (.string "0x-4"))⟩,
  ⟨⟨"underscore", "out = int(\"1_0\", 0)\n",
    "shared", none, none, "int: invalid literal with base 0: 1_0", none⟩, some (.intLiteral 0 (.string "1_0"))⟩,
  ⟨⟨"unicode", "out = int(\"١\")\n",
    "shared", none, none, "int: invalid literal with base 10: ١", none⟩, some (.intLiteral 10 (.string "١"))⟩,
  ⟨⟨"unknown_first", "out = int(base=None, bogus=1)\n",
    "shared", none, none, "int: unexpected keyword argument \"bogus\"", none⟩, some (.unexpectedKeyword "bogus")⟩,
  ⟨⟨"whitespace", "out = int(\" 42\")\n",
    "shared", none, none, "int: invalid literal with base 10:  42", none⟩, some (.intLiteral 10 (.string " 42"))⟩,
  ⟨⟨"wide_text", "out = int(\"0\" * 4096 + \"7\")\n",
    "wider", some "7", none, "", none⟩, some (.intTextLimit 4097)⟩]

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
  return decide (error = expected.map Modules.Error.runtime) && state.iterators == caller.iterators &&
    (state.bindingValue scratch).toOption == some sentinel &&
    render reached "events" == fixture.events && render reached "out" == expectedValue

set_option maxRecDepth 8192 in
#guard controls.all check

-- Direct boundary including an invalid UTF-8 byte string, not a bytes value.
#guard (Id.run do
  let raw := Lists.Value.ofStringBytes #[255]
  let state : State := { heap := #[⟨.list [], false⟩], iterators := [0, 91, 0] }
  let .error (.intLiteral 10 text) reached := Builtins.invoke .intConvert ⟨[raw], []⟩ state | return false
  let .ok (.scalar (.int 35)) final := Builtins.invoke .intConvert
    ⟨[.string "Z", .scalar (.int 36)], []⟩ state | return false
  return text == raw && reached.iterators == state.iterators && final.iterators == state.iterators &&
    decide (reached.heap = state.heap ∧ final.heap = state.heap))

end Silmaril.Languages.Starlark.Frontend.Module.IntConversionChecks
