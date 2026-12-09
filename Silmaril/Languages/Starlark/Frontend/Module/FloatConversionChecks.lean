module

public import Silmaril.Languages.Starlark.Frontend.Module.InlineDefinitionChecks
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.FloatConversionChecks

open Lists Functions Modules

-- Exact calls from pinned float.star (63, 312–348), with explicit out wrappers.
private def controls : List (InlineDefinitionChecks.Fixture × Option Lists.Error) := [
  ⟨⟨"corpus_bad_exponent", "out = float(\"1e100.0\")\n",
     "shared", none, none, "invalid float literal: 1e100.0", none⟩, some (.floatLiteral (.string "1e100.0"))⟩,
  ⟨⟨"corpus_bigint", "out = float(123 << 500 << 500 << 50)\n",
     "shared", none, none, "int too large to convert to float", none⟩, some .floatIntegerRange⟩,
  ⟨⟨"corpus_bigtext", "out = float(str(-123 << 500 << 500 << 50))\n",
     "shared", none, none, "floating-point number too large", none⟩, some .floatTextRange⟩,
  ⟨⟨"corpus_decimal", "out = float(\"1.1\")\n",
     "shared", some "1.1", none, "", none⟩, none⟩,
  ⟨⟨"corpus_false", "out = float(False)\n",
     "shared", some "0.0", none, "", none⟩, none⟩,
  ⟨⟨"corpus_identity", "out = float(1.1)\n",
     "shared", some "1.1", none, "", none⟩, none⟩,
  ⟨⟨"corpus_infinity", "out = str(float(\"-iNFiniTy\"))\n",
     "shared", some "\"-inf\"", none, "", none⟩, none⟩,
  ⟨⟨"corpus_int", "out = float(123)\n",
     "shared", some "123.0", none, "", none⟩, none⟩,
  ⟨⟨"corpus_large", "out = float(123 * 1000000 * 1000000 * 1000000 * 1000000 * 1000000)\n",
     "shared", some "1.23e+32", none, "", none⟩, none⟩,
  ⟨⟨"corpus_nan", "out = float(\"-nan\")\n",
     "shared", some "nan", none, "", none⟩, none⟩,
  ⟨⟨"corpus_neg", "out = float(\"-1.1\")\n",
     "shared", some "-1.1", none, "", none⟩, none⟩,
  ⟨⟨"corpus_pos", "out = float(\"+1.1\")\n",
     "shared", some "1.1", none, "", none⟩, none⟩,
  ⟨⟨"corpus_range", "out = float(\"1e1000\")\n",
     "shared", none, none, "floating-point number too large", none⟩, some .floatTextRange⟩,
  ⟨⟨"corpus_tie", r#"p53 = 1 << 53
out = float(p53+1) - (p53+1)
"#,
     "shared", some "0.0", none, "", none⟩, none⟩,
  ⟨⟨"corpus_trailing", "out = float(\"1.1abc\")\n",
     "shared", none, none, "invalid float literal: 1.1abc", none⟩, some (.floatLiteral (.string "1.1abc"))⟩,
  ⟨⟨"corpus_true", "out = float(True)\n",
     "shared", some "1.0", none, "", none⟩, none⟩,
  ⟨⟨"corpus_type", "out = float(None)\n",
     "shared", none, none, "float got NoneType, want number or string", none⟩, some (.builtinType .floatConvert (.scalar .none))⟩,
  ⟨⟨"corpus_zero", "out = float()\n",
     "shared", some "0.0", none, "", none⟩, none⟩,
  ⟨⟨"hex", "out = float(\"0x_1.1p+2\")\n",
     "shared", some "4.25", none, "", none⟩, none⟩,
  ⟨⟨"hex_overflow_tie", "out = float(\"0x1.fffffffffffff8p1023\")\n",
     "shared", none, none, "floating-point number too large", none⟩, some .floatTextRange⟩,
  ⟨⟨"integer_ties", "out = (int(float(9007199254740993)), int(float(9007199254740995)))\n",
     "shared", some "(9007199254740992, 9007199254740996)", none, "", none⟩, none⟩,
  ⟨⟨"keyword_first", "out = float(1, 2, x=3)\n",
     "shared", none, none, "float does not accept keyword arguments", none⟩, some .floatKeyword⟩,
  ⟨⟨"range_syntax", "out = float(\"0x1p+1024!\")\n",
     "shared", none, none, "invalid float literal: 0x1p+1024!", none⟩, some (.floatLiteral (.string "0x1p+1024!"))⟩,
  ⟨⟨"sample_rows", r#"rows = [("idle", "-0.0"), ("warm", "1.25e+1"), ("trim", "0x1.8p+1")]
out = [(name, float(reading)) for name, reading in rows]
"#,
     "shared", some "[(\"idle\", -0.0), (\"warm\", 12.5), (\"trim\", 3.0)]", none, "", none⟩, none⟩,
  ⟨⟨"signed_zero", "out = str(float(\"-0x1p-1075\"))\n",
     "shared", some "\"-0.0\"", none, "", none⟩, none⟩,
  ⟨⟨"subnormal_normal", "out = float(\"0x0.fffffffffffff8p-1022\")\n",
     "shared", some "2.2250738585072014e-308", none, "", none⟩, none⟩,
  ⟨⟨"alias_and_shadow", r#"parse = float
def outer(float): return float([7])
out = (parse(*["0x1.1p+2"], **{}), outer(len))
"#,
     "shared", some "(4.25, 1)", none, "", none⟩, none⟩,
  ⟨⟨"arity_before_conversion", "out = float(\"\", 2)\n",
     "shared", none, none, "float got 2 arguments, wants 1", none⟩, some (.builtinArity .floatConvert 0 1 2)⟩,
  ⟨⟨"bad_digits_separator", "out = float(\"1__0\")\n",
     "shared", none, none, "invalid float literal: 1__0", none⟩, some (.floatLiteral (.string "1__0"))⟩,
  ⟨⟨"bad_exponent_separator", "out = float(\"0x1p-1_\")\n",
     "shared", none, none, "invalid float literal: 0x1p-1_", none⟩, some (.floatLiteral (.string "0x1p-1_"))⟩,
  ⟨⟨"binary_power_limit", "out = float(\"-0x1p-4097\")\n",
     "wider", some "-0.0", none, "", none⟩, some (.floatExponentLimit (-4097))⟩,
  ⟨⟨"empty_text", "out = float(\"\")\n",
     "shared", none, none, "float: empty string", none⟩, some .floatEmptyText⟩,
  ⟨⟨"float_identity", "out = (float(-0.0), float(float(\"-Inf\")), float(float(\"-NaN\")))\n",
     "shared", some "(-0.0, -inf, nan)", none, "", none⟩, none⟩,
  ⟨⟨"invalid", "out = float(x=1, 2)\n", "invalid", none, none,
     "positional argument may not follow named", some (.callOrder .positionalAfterNamed)⟩, none⟩,
  ⟨⟨"length_boundary", "out = float(\"0\" * 767 + \"1\")\n",
     "shared", some "1.0", none, "", none⟩, none⟩,
  ⟨⟨"max_finite", "out = float(\"0x1.fffffffffffff7p1023\")\n",
     "shared", some "1.7976931348623157e+308", none, "", none⟩, none⟩,
  ⟨⟨"normal_parity", "out = (float(\"0x1.00000000000008p0\"), float(\"0x1.00000000000018p0\"))\n",
     "shared", some "(1.0, 1.0000000000000004)", none, "", none⟩, none⟩,
  ⟨⟨"not_binary", "out = float(\"0b1\")\n",
     "shared", none, none, "invalid float literal: 0b1", none⟩, some (.floatLiteral (.string "0b1"))⟩,
  ⟨⟨"numeric_power_digits", "out = float(\"1e+_3\")\n",
     "shared", none, none, "invalid float literal: 1e+_3", none⟩, some (.floatLiteral (.string "1e+_3"))⟩,
  ⟨⟨"one_keyword", "out = float(x=1)\n",
     "shared", none, none, "float does not accept keyword arguments", none⟩, some .floatKeyword⟩,
  ⟨⟨"only_dot", "out = float(\".\")\n",
     "shared", none, none, "invalid float literal: .", none⟩, some (.floatLiteral (.string "."))⟩,
  ⟨⟨"only_sign", "out = float(\"-\")\n",
     "shared", none, none, "invalid float literal: -", none⟩, some (.floatLiteral (.string "-"))⟩,
  ⟨⟨"operand_effects", r#"events = []
def note(i, x): events.append(i); return x
out = float(note(1, ""), note(2, 4), value=note(3, None))
"#,
     "shared", none, some "[1, 2, 3]", "float does not accept keyword arguments", none⟩, some .floatKeyword⟩,
  ⟨⟨"operand_fault", r#"events = []
def note(i): events.append(i); return 1 // 0
out = float(note(1), value=note(2))
"#,
     "shared", none, some "[1]", "floored division by zero", none⟩, some (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨⟨"power_boundary", "out = float(\"1e4096\")\n",
     "shared", none, none, "floating-point number too large", none⟩, some .floatTextRange⟩,
  ⟨⟨"power_limit", "out = float(\"1e4097\")\n",
     "wider", none, none, "floating-point number too large", none⟩, some (.floatExponentLimit 4097)⟩,
  ⟨⟨"radix_bad_digit", "out = float(\"0xg.p0\")\n",
     "shared", none, none, "invalid float literal: 0xg.p0", none⟩, some (.floatLiteral (.string "0xg.p0"))⟩,
  ⟨⟨"radix_dot_separator", "out = float(\"0x_.1p0\")\n",
     "shared", none, none, "invalid float literal: 0x_.1p0", none⟩, some (.floatLiteral (.string "0x_.1p0"))⟩,
  ⟨⟨"radix_missing_power", "out = float(\"0x1\")\n",
     "shared", none, none, "invalid float literal: 0x1", none⟩, some (.floatLiteral (.string "0x1"))⟩,
  ⟨⟨"range_with_suffix", "out = float(\"1e1000z\")\n",
     "shared", none, none, "invalid float literal: 1e1000z", none⟩, some (.floatLiteral (.string "1e1000z"))⟩,
  ⟨⟨"round_from_int_below", "out = float((((1 << 500) << 500) << 24) - ((1 << 500) << 470) - 1)\n",
     "shared", some "1.7976931348623157e+308", none, "", none⟩, none⟩,
  ⟨⟨"round_from_int_tie", "out = float((((1 << 500) << 500) << 24) - ((1 << 500) << 470))\n",
     "shared", none, none, "int too large to convert to float", none⟩, some .floatIntegerRange⟩,
  ⟨⟨"sorted_builtin_key", "out = sorted([\"9\", \"2\", \"10\"], key=float)\n",
     "shared", some "[\"2\", \"9\", \"10\"]", none, "", none⟩, none⟩,
  ⟨⟨"special_variants", "out = (float(\"+INF\"), float(\"-Inf\"), float(\"+iNfInItY\"), float(\"-NaN\"), float(\"+nAN\"))\n",
     "shared", some "(+inf, -inf, +inf, nan, nan)", none, "", none⟩, none⟩,
  ⟨⟨"subnormal_parity", "out = (float(\"0x1p-1075\"), float(\"0x3p-1075\"), float(\"0x5p-1075\"))\n",
     "shared", some "(0.0, 1e-323, 1e-323)", none, "", none⟩, none⟩,
  ⟨⟨"syntax_before_power_limit", "out = float(\"1e4097!\")\n",
     "shared", none, none, "invalid float literal: 1e4097!", none⟩, some (.floatLiteral (.string "1e4097!"))⟩,
  ⟨⟨"text_spellings", "out = (float(\".75\"), float(\"15.\"), float(\"+001_2.5e-0_1\"), float(\"-0X.8P+1\"), float(\"0x_9_Ap-1_0\"))\n",
     "shared", some "(0.75, 15.0, 1.25, -1.0, 0.150390625)", none, "", none⟩, none⟩,
  ⟨⟨"too_long", "out = float(\"0\" * 768 + \"1\")\n",
     "wider", some "1.0", none, "", none⟩, some (.floatTextLimit 769)⟩,
  ⟨⟨"trailing_special", "out = float(\"-Infinit\")\n",
     "shared", none, none, "invalid float literal: -Infinit", none⟩, some (.floatLiteral (.string "-Infinit"))⟩,
  ⟨⟨"unicode_digits", "out = float(\"١.٠\")\n",
     "shared", none, none, "invalid float literal: ١.٠", none⟩, some (.floatLiteral (.string "١.٠"))⟩,
  ⟨⟨"unicode_minus", "out = float(\"−1.0\")\n",
     "shared", none, none, "invalid float literal: −1.0", none⟩, some (.floatLiteral (.string "−1.0"))⟩,
  ⟨⟨"whitespace", "out = float(\" 1.0\")\n",
     "shared", none, none, "invalid float literal:  1.0", none⟩, some (.floatLiteral (.string " 1.0"))⟩,
  ⟨⟨"zero_with_huge_power", "out = str(float(\"-0x0p999999999999999999\"))\n",
     "shared", some "\"-0.0\"", none, "", none⟩, none⟩]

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

-- Exact words, not display text. In particular signed zero and NaN payloads
-- must survive ordinary calls, and halfway points choose the even low bit.
private def bitCases : List (String × UInt64) := [
  ("out = float(-0.0)\n", 0x8000000000000000),
  ("out = float(\"-0x1p-1075\")\n", 0x8000000000000000),
  ("out = float(\"0x3p-1075\")\n", 2),
  ("out = float(\"0x5p-1075\")\n", 2),
  ("out = float(\"0x0.fffffffffffff8p-1022\")\n", 0x0010000000000000),
  ("out = float(\"0x1.00000000000008p0\")\n", 0x3ff0000000000000),
  ("out = float(\"0x1.00000000000018p0\")\n", 0x3ff0000000000002),
  ("out = float(\"-0x1.fffffffffffff7p1023\")\n", 0xffefffffffffffff),
  ("out = float(float(\"-nAn\"))\n", 0x7ff8000000000001),
  ("out = float(float(\"-Inf\"))\n", 0xfff0000000000000)]

#guard bitCases.all fun (source, bits) =>
  match runUtf8 source.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (.scalar (.float bits))
  | _ => false

-- Passing an existing NaN through is not a canonicalization operation.
#guard (Id.run do
  let bits : UInt64 := 0xfff800000000babe
  let raw := Lists.Value.ofStringBytes #[255]
  let state : State := { heap := #[⟨.list [], false⟩], iterators := [0, 91, 0] }
  let .error (.floatLiteral text) reached := Builtins.invoke .floatConvert ⟨[raw], []⟩ state | return false
  let .ok (.scalar (.float finalBits)) final := Builtins.invoke .floatConvert
    ⟨[.scalar (.float bits)], []⟩ state | return false
  return text == raw && finalBits == bits && reached.iterators == state.iterators &&
    final.iterators == state.iterators && decide (reached.heap = state.heap ∧ final.heap = state.heap))

end Silmaril.Languages.Starlark.Frontend.Module.FloatConversionChecks
