module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Functions.Builtins.Fail.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Frontend.Module.FailChecks

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Modules

inductive Expect where
  | explicit
  | fault (error : Lists.Error)
  | intake

structure Fixture where
  name : String
  source : String
  category : String
  goMessage : Array UInt8
  events : String
  expected : Expect

-- The four corpus sources include the unreachable statement after fail().
def fixtures : List Fixture := [
  ⟨"bad_source_repeat", r#"fail(sep="/", sep=".")
"#,
    "invalid", "keyword argument \"sep\" is repeated".toUTF8.data, "", .intake⟩,
  ⟨"bad_spread_mapping", r#"events = []
def mark(n, v):
    events.append(n)
    return v
fail(*mark(1, ["x"]), **mark(2, {7: "x"}))
"#,
    "shared", "keywords must be strings, not int".toUTF8.data, "[1, 2]", .fault (.keywordMustBeString (.scalar (.int 7)))⟩,
  ⟨"before_render", r#"x = []
x.append(x)
fail(x, sep=None)
"#,
    "shared", "fail: for parameter \"sep\": got NoneType, want string".toUTF8.data, "<nil>", .fault (.failSeparatorType (.scalar .none))⟩,
  ⟨"corpus_empty", r#"fail() ### `fail: $`
x = 1//0 # unreachable
"#,
    "shared", "fail: ".toUTF8.data, "<nil>", .explicit⟩,
  ⟨"corpus_many", r#"fail(1, 2, 3) ### `fail: 1 2 3`
"#,
    "shared", "fail: 1 2 3".toUTF8.data, "<nil>", .explicit⟩,
  ⟨"corpus_one", r#"fail(1) ### `fail: 1`
"#,
    "shared", "fail: 1".toUTF8.data, "<nil>", .explicit⟩,
  ⟨"corpus_sep", r#"fail(1, 2, 3, sep="/") ### `fail: 1/2/3`
"#,
    "shared", "fail: 1/2/3".toUTF8.data, "<nil>", .explicit⟩,
  ⟨"counted_spread", r#"events = []
def mark(n, v):
    events.append(n)
    return v
fail(mark(1, "p"), *mark(2, ["x", 3]), **mark(3, {"sep": "/"}))
"#,
    "shared", "fail: p/x/3".toUTF8.data, "[1, 2, 3]", .explicit⟩,
  ⟨"cp_spread", r#"events = []
def mark(n, v):
    events.append(n)
    return v
fail(*mark(1, "é😿".codepoints()), **mark(2, {"sep": "/"}))
"#,
    "wider", "fail: é/😿".toUTF8.data, "[1, 2]", .fault (.invalidStar)⟩,
  ⟨"cyclic", r#"x = []
x.append(x)
fail(x)
"#,
    "wider", "fail: [[...]]".toUTF8.data, "<nil>", .fault (.renderListCycle 1)⟩,
  ⟨"duplicate_wins_type", r#"fail(2, sep=":", **{"sep": None})
"#,
    "shared", "fail: got multiple values for keyword argument \"sep\"".toUTF8.data, "<nil>", .fault (.multipleArgumentValues "sep")⟩,
  ⟨"dynamic_duplicate", r#"events = []
def mark(n, v):
    events.append(n)
    return v
fail(mark(1, 2), sep=mark(2, ":"), **mark(3, {"sep": "."}))
"#,
    "shared", "fail: got multiple values for keyword argument \"sep\"".toUTF8.data, "[1, 2, 3]", .fault (.multipleArgumentValues "sep")⟩,
  ⟨"empty_sep", r#"fail("A\x00", "B\n", sep="")
"#,
    "shared", "fail: A\x00B\n".toUTF8.data, "<nil>", .explicit⟩,
  ⟨"inside_loop", r#"events = []
xs = [1]
def f():
    for i in xs:
        for j in xs:
            events.append(i+j)
            fail(xs, events, sep=":")
    events.append(99)
f()
"#,
    "shared", "fail: [1]:[2]".toUTF8.data, "[2]", .explicit⟩,
  ⟨"late_mutation", r#"events = []
xs = []
def edit():
    xs.append(7)
    events.append(1)
    return xs
out = fail(xs, edit(), sep="/")
events.append(99)
"#,
    "shared", "fail: [7]/[7]".toUTF8.data, "[1]", .explicit⟩,
  ⟨"limit_above", r#"fail("x" * 65531)
"#,
    "wider", "fail: ".toUTF8.data ++ (Array.replicate 65531 120), "<nil>", .fault (.sequenceSizeLimit 65537)⟩,
  ⟨"limit_exact", r#"fail("x" * 65530)
"#,
    "shared", "fail: ".toUTF8.data ++ (Array.replicate 65530 120), "<nil>", .explicit⟩,
  ⟨"limit_separator", r#"fail("a", "b", sep="x" * 65529)
"#,
    "wider", "fail: a".toUTF8.data ++ (Array.replicate 65529 120) ++ "b".toUTF8.data, "<nil>", .fault (.sequenceSizeLimit 65537)⟩,
  ⟨"malformed_source", r#"fail(1, sep=)
"#,
    "invalid", "got ')', want primary expression".toUTF8.data, "", .intake⟩,
  ⟨"operand_fault", r#"events = []
def mark(n, v):
    events.append(n)
    return v
fail(mark(1, "A"), mark(2, 1) // 0, sep=mark(3, None), later=mark(4, False))
"#,
    "shared", "floored division by zero".toUTF8.data, "[1, 2]", .fault (.scalarOperation (.zeroDivisor .floorDiv))⟩,
  ⟨"oversized_suffix_unreached", r#"fail("x" * 65531, range(3))
"#,
    "wider", "fail: ".toUTF8.data ++ (Array.replicate 65531 120) ++ " range(3)".toUTF8.data, "<nil>", .fault (.sequenceSizeLimit 65537)⟩,
  ⟨"raw_and_aggregate", r#"fail("é"[0], ["A\0", (True,), {"b": 3}], sep="😿"[1:2])
"#,
    "shared", "fail: ß[\"A\\x00\", (True,), {\"b\": 3}]".toUTF8.data, "<nil>", .explicit⟩,
  ⟨"raw_message", r#"fail("é"[0])
"#,
    "shared", #[102, 97, 105, 108, 58, 32, 195], "<nil>", .explicit⟩,
  ⟨"separator_unused", r#"fail("ok", sep="x" * 65536)
"#,
    "shared", "fail: ok".toUTF8.data, "<nil>", .explicit⟩,
  ⟨"stdout_control", r#"fail(None, True, -0.0, 1.25, ("é",), {"root": [1, 2]}, sep=" :: ")
"#,
    "shared", "fail: None :: True :: -0.0 :: 1.25 :: (\"é\",) :: {\"root\": [1, 2]}".toUTF8.data, "<nil>", .explicit⟩,
  ⟨"typo", r#"fail(sEp=7)
"#,
    "shared", "fail: unexpected keyword argument \"sEp\" (did you mean sep?)".toUTF8.data, "<nil>", .fault (.builtinKeyword .fail "sEp")⟩,
  ⟨"unsupported_range", r#"fail(range(3))
"#,
    "wider", "fail: range(3)".toUTF8.data, "<nil>", .fault (.builtinType (.stringRender .str) (.range ⟨0, 3, 1, by decide⟩))⟩,
  ⟨"validation_first_type", r#"events = []
def mark(n, v):
    events.append(n)
    return v
fail(mark(1, "A"), mark(2, 7), sep=mark(3, None), later=mark(4, False))
"#,
    "shared", "fail: for parameter \"sep\": got NoneType, want string".toUTF8.data, "[1, 2, 3, 4]", .fault (.failSeparatorType (.scalar .none))⟩,
  ⟨"validation_first_unknown", r#"events = []
def mark(n, v):
    events.append(n)
    return v
fail(mark(1, 7), later=mark(2, False), sep=mark(3, 9))
"#,
    "shared", "fail: unexpected keyword argument \"later\"".toUTF8.data, "[1, 2, 3]", .fault (.builtinKeyword .fail "later")⟩,
  ⟨"validation_short_sep", r#"fail(sep=[])
"#,
    "shared", "fail: for parameter \"sep\": got list, want string".toUTF8.data, "<nil>", .fault (.failSeparatorType (.list 0))⟩]

private def render (state : State) (name : String) : String :=
  match state.bindingValue (globalSlot name) with
  | .error _ => "<nil>"
  | .ok value => ((Builtins.stringRenderIn state.heap .repr value).toOption.bind Lists.Value.stringBytes?).bind
      (fun bytes => String.fromUTF8? ⟨bytes⟩) |>.getD "<bad value>"

private def check (f : Fixture) : Bool := Id.run do
  let parsed := parseUtf8 f.source.toUTF8
  if let .intake := f.expected then
    return match runUtf8 f.source.toUTF8 with
    | .error (.frontend d) =>
      f.name == "malformed_source" && d.kind == .expected "an expression" &&
        d.span == ⟨⟨12, 1, 13⟩, ⟨13, 1, 14⟩⟩
    | .error (.validation (.validation (.syntax (.duplicateExplicitKeyword name)))) =>
      f.name == "bad_source_repeat" && name == "sep"
    | _ => false
  let .ok parsed := parsed | return false
  let .ok resolved := Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91, 91] }
  let .error (.runtime fault) state := initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let observed := { state with slots := (enter resolved.source caller).slots }
  let expected := match f.expected with
    | .explicit => .explicitFail f.goMessage
    | .fault error => error
    | .intake => fault
  return fault == expected && render observed "events" == f.events && render observed "out" == "<nil>" &&
    (f.name != "inside_loop" || render observed "xs" == "[1]") &&
    (f.name != "corpus_empty" || render observed "x" == "<nil>") &&
    (f.name != "cyclic" || (observed.bindingValue (globalSlot "x")).toOption == some (.list 1)) &&
    (state.slots (globalSlot "events")).isNone && state.iterators == caller.iterators

#guard fixtures.all check

end Silmaril.Languages.Starlark.Frontend.Module.FailChecks
