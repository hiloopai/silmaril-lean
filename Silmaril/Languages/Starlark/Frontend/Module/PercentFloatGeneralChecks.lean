module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Modules (globalSlot)

private def setup : String := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
"#

/-- Source and its shared exact byte observations, including raw and capped output. -/
public def percentFloatGeneralSuccess : List (String × String × List (String × ByteArray)) :=
  [("finite", setup ++ r#"
zeros = "%g|%G" % (0.0, -0.0)
lower = "%g|%G|%g" % (9.999999999999999e-5, 1e-4, 0.00010000000000000002)
upper = "%G|%g|%G" % (999999.9999999999, 1e6, 1.0000000000000001e6)
fixed = "%g|%G|%g" % (100000, 1200.25, -1.25)
extremes = "%g|%G|%g|%G" % (5e-324, -2.225073858507201e-308, 2.2250738585072014e-308, -1.7976931348623157e308)
ties = "%g|%G" % (1.00000762939453125, -1.00002288818359375)
coerce = "%g|%G" % (9007199254740993, -9007199254740995)
raw = "".join(["é".elems()[0], "%G"]) % -1e6
table = {"x": 1.25}
def reached():
    table["x"] = note(2, 1e6)
    return table
named = note(1, "%%%(x)G") % reached()
at_cap = ("a"*65533 + "%g") % 1.0
mixed = "%f|%g|%E|%G" % (1.0, 1.0, 1.0, 1.0)
"#, [
    ("zeros", "0.0|-0.0".toUTF8),
    ("lower", "9.999999999999999e-05|0.0001|0.00010000000000000002".toUTF8),
    ("upper", "999999.9999999999|1e+06|1.0000000000000001E+06".toUTF8),
    ("fixed", "100000.0|1200.25|-1.25".toUTF8),
    ("extremes", "5e-324|-2.225073858507201E-308|2.2250738585072014e-308|-1.7976931348623157E+308".toUTF8),
    ("ties", "1.0000076293945312|-1.0000228881835938".toUTF8),
    ("coerce", "9.007199254740992e+15|-9.007199254740996E+15".toUTF8),
    ("raw", ⟨#[195] ++ "-1E+06".toUTF8.data⟩), ("named", "%1E+06".toUTF8),
    ("at_cap", (String.ofList (List.replicate 65533 'a') ++ "1.0").toUTF8),
    ("mixed", "1.000000|1.0|1.000000E+00|1.0".toUTF8)]),
   ("special", r#"
inf = 1e308 * 1e308
nan = inf - inf
special = "%g|%G|%g|%G|%g|%G" % (inf, inf, -inf, -inf, nan, -nan)
overflow = (((1 << 500) << 500) << 24) - ((1 << 500) << 470)
threshold = "%g|%G|%g|%G" % (overflow - 1, -(overflow - 1), overflow, -overflow)
wide = "%G|%g" % ((((1 << 500) << 500) << 100), -(((1 << 500) << 500) << 100))
"#, [("special", "+inf|+inf|-inf|-inf|nan|nan".toUTF8),
    ("threshold", "1.7976931348623157e+308|-1.7976931348623157E+308|+inf|-inf".toUTF8),
    ("wide", "+inf|-inf".toUTF8)])]

private def faultCall (template rhs : String) : String :=
  setup ++ "out = note(1, '" ++ template ++ "') % note(2, " ++ rhs ++ ")\n"

private def late : String := setup ++ "zone = '" ++ String.singleton (Char.ofNat 0x200B) ++
  "'\nout = note(1, '%r%G') % note(2, (zone*10923, 'bad'))\n"

/-- Each shared fault records both the checked error and the exact pinned Go message.
Only the final output size limit is specific to the checked profile. -/
public def percentFloatGeneralFailures : List (String × String × Error × Option String) :=
  [("bad_type", faultCall "%g" "True", .percentFloatType 103 (.scalar (.bool true)),
      some "%g format requires float, not bool"),
   ("upper_type", faultCall "%G" "None", .percentFloatType 71 (.scalar .none),
      some "%G format requires float, not NoneType"),
   ("missing", faultCall "%(x).2G" "{}", .percentMissingKey [120], some "key not found: x"),
   ("exhausted", faultCall "%.2g" "()", .percentNotEnough, some "not enough arguments for format string"),
   ("surplus", faultCall "%G" "(1, 2)", .percentTooMany, some "too many arguments for format string"),
   ("first_field", faultCall "%g%.2G" "('x', 0)", .percentFloatType 103 (.string "x"),
      some "%g format requires float, not string"),
   ("precision", faultCall "%.2g" "1.25", .percentUnknown 46, some "unknown conversion %."),
   ("width", faultCall "%10G" "1.25", .percentUnknown 49, some "unknown conversion %1"),
   ("flag", faultCall "%+10.2G" "1.25", .percentUnknown 43, some "unknown conversion %+"),
   ("star", faultCall "%*g" "(3, 1.25)", .percentUnknown 42, some "unknown conversion %*"),
   ("named_precision", faultCall "%(x).2G" "{'x': 1.25}", .percentUnknown 46, some "unknown conversion %."),
   ("late", late, .percentFloatType 71 (.string "bad"), some "%G format requires float, not string"),
   ("oversized", setup ++ "out = note(1, '%G' + 'a'*65532) % note(2, 1e6)\n", .sequenceSizeLimit 65537, none)]

private def checkEffects (heap : Heap) (value : Lists.Value) (frozen : Bool) : Bool :=
  match value with
  | .list addr =>
    match heap[addr]? with
    | some ⟨.list effects, actual⟩ => actual == frozen && effects == [.scalar (.int 1), .scalar (.int 2)]
    | _ => false
  | _ => false

private def checkSuccess (name source : String) (expected : List (String × ByteArray)) : Bool :=
  match runUtf8 source.toUTF8 with
  | .ok (.ok published state) =>
    state.iterators.isEmpty &&
    (name != "finite" || (published.exports.lookup "events").any (fun value => checkEffects state.heap value true)) &&
    expected.all fun (global, bytes) => published.exports.lookup global == some (Lists.Value.ofStringBytes bytes.data)
  | _ => false

private def checkFault (source : String) (expected : Error) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok events := frame.bindingValue (globalSlot "events") | return false
  return reached.iterators == caller.iterators && checkEffects frame.heap events false &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && error == expected

#guard percentFloatGeneralSuccess.all fun (name, source, values) => checkSuccess name source values
#guard percentFloatGeneralFailures.all fun (_, source, error, _) => checkFault source error

end Silmaril.Languages.Starlark.Frontend.Module
