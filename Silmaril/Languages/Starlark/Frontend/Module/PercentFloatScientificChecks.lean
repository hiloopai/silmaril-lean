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

/-- Shared source and exact byte expectations for Lean and the pinned Go oracle. -/
public def percentFloatScientificSuccess : List (String × String × List (String × ByteArray)) :=
  [("finite", setup ++ r#"
zeros = "%e|%E" % (0.0, -0.0)
extremes = "%e|%E|%e|%E" % (5e-324, -2.225073858507201e-308, 2.2250738585072014e-308, -1.7976931348623157e308)
ties = "%e|%e|%E|%E" % (1.0078125, 1.0234375, -1.0078125, -1.0234375)
carry = "%e|%E|%e|%E|%e" % (0.99999999, 9999999.5, 9.9999996e99, 9.9999996e-10, 9.9999994)
coerce = "%e|%E" % (0, 123456789012345678901234567890)
raw = "".join(["é".elems()[0], "%E"]) % -1.25
table = {"x": 1.25}
def reached():
    table["x"] = note(2, -0.125)
    return table
named = note(1, "%%%(x)E") % reached()
at_cap = ("a"*65524 + "%e") % 1.25
"#, [
    ("zeros", "0.000000e+00|-0.000000E+00".toUTF8),
    ("extremes", "4.940656e-324|-2.225074E-308|2.225074e-308|-1.797693E+308".toUTF8),
    ("ties", "1.007812e+00|1.023438e+00|-1.007812E+00|-1.023438E+00".toUTF8),
    ("carry", "1.000000e+00|1.000000E+07|1.000000e+100|1.000000E-09|9.999999e+00".toUTF8),
    ("coerce", "0.000000e+00|1.234568E+29".toUTF8),
    ("raw", ⟨#[195] ++ "-1.250000E+00".toUTF8.data⟩),
    ("named", "%-1.250000E-01".toUTF8),
    ("at_cap", (String.ofList (List.replicate 65524 'a') ++ "1.250000e+00").toUTF8)]),
   ("special", r#"
inf = 1e308 * 1e308
nan = inf - inf
special = "%e|%E|%e|%E|%e|%E" % (inf, inf, -inf, -inf, nan, -nan)
overflow = (((1 << 500) << 500) << 24) - ((1 << 500) << 470)
threshold = "%e|%E|%e|%E" % (overflow - 1, -(overflow - 1), overflow, -overflow)
wide = "%E|%e" % ((((1 << 500) << 500) << 100), -(((1 << 500) << 500) << 100))
"#, [("special", "+inf|+inf|-inf|-inf|nan|nan".toUTF8),
    ("threshold", "1.797693e+308|-1.797693E+308|+inf|-inf".toUTF8), ("wide", "+inf|-inf".toUTF8)])]

private def faultCall (template rhs : String) : String :=
  setup ++ "out = note(1, '" ++ template ++ "') % note(2, " ++ rhs ++ ")\n"

/-- The last field faults even though the successfully rendered prefix alone exceeds the cap. -/
private def late : String := setup ++ "zone = '" ++ String.singleton (Char.ofNat 0x200B) ++
  "'\nout = note(1, '%r%e') % note(2, (zone*10923, 'bad'))\n"

public def percentFloatScientificFailures : List (String × String × Error) :=
  [("bad_type", faultCall "%e" "True", .percentFloatType 101 (.scalar (.bool true))),
   ("upper_type", faultCall "%E" "None", .percentFloatType 69 (.scalar .none)),
   ("missing", faultCall "%(x)E" "{}", .percentMissingKey [120]),
   ("no_arg", faultCall "%e" "()", .percentNotEnough),
   ("surplus", faultCall "%E" "(1, 2)", .percentTooMany),
   ("first_field", faultCall "%e%q" "('x', 0)", .percentFloatType 101 (.string "x")),
   ("flags", faultCall "%+10.2E" "1.25", .percentUnknown 43),
   ("oversized", setup ++ "out = note(1, '%e' + 'a'*65525) % note(2, 1.25)\n", .sequenceSizeLimit 65537),
   ("late", late, .percentFloatType 101 (.string "bad")),
   ("shortest_lower", faultCall "%g" "1.0", .percentUnsupported 103),
   ("shortest_upper", faultCall "%G" "1.0", .percentUnsupported 71)]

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

#guard percentFloatScientificSuccess.all fun (name, source, values) => checkSuccess name source values
#guard percentFloatScientificFailures.all fun (_, source, error) => checkFault source error

end Silmaril.Languages.Starlark.Frontend.Module
