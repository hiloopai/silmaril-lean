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

private def shared : String := setup ++ r#"
zero = "%d|%i" % (0.0, -0.0)
tiny = "%d|%i|%d|%i" % (5e-324, -5e-324, 2.225073858507201e-308, -2.2250738585072014e-308)
fractions = note(1, "%d|%i|%d|%i|%d|%i") % note(2, (3.99, -3.99, 0.9999999999999999, -0.9999999999999999, 1.0, -1.0))
edge = "%d|%d|%d|%i" % (9223372036854774784.0, 9223372036854775808.0, -9223372036854775808.0, -9223372036854777856.0)
wide = "%d|%i" % (18446744073709551616.0, -18446744073709551616.0)
largest = "%d" % 1.7976931348623157e308
table = {"x": 1.0}
def reached():
    table["x"] = note(4, -2.875)
    return table
named = note(3, "%(x)i") % reached()
at_cap = ("a"*65532 + "%d") % 1234.75
"#

private def radix : String := setup ++ r#"
all = note(1, "%o|%x|%X|%o") % note(2, (-9.75, 255.875, -255.625, -5e-324))
wide = "%x|%X|%o" % (18446744073709551616.0, -18446744073709551616.0, 9223372036854775808.0)
named = "%(x)X" % {"x": 2748.875}
"#

private def raw : String := r#"
lead = "é".elems()[0]
out = "".join([lead, "%X"]) % 255.875
"#

private def nonfinite : String := r#"
inf = 1e308 * 1e308
nan = inf - inf
"#

private def faultCall (template rhs : String) : String :=
  setup ++ nonfinite ++ "out = note(1, '" ++ template ++ "') % note(2, " ++ rhs ++ ")\n"

private def oversized : String :=
  setup ++ "out = note(1, 'a'*65533 + '%d') % note(2, 1234.75)\n"

private def lateInfinity : String :=
  setup ++ nonfinite ++ "zone = '" ++ String.singleton (Char.ofNat 0x200B) ++
    "'\nout = note(1, '%r%d') % note(2, (zone*10923, inf))\n"

private def failures : List (String × String × Error) :=
  [("infinity_d", faultCall "%d" "inf", .percentFloatInfinity 100),
   ("nan_i", faultCall "%i" "nan", .percentFloatNaN 105),
   ("negative_infinity_o", faultCall "%o" "-inf", .percentFloatInfinity 111),
   ("nan_x", faultCall "%x" "nan", .percentFloatNaN 120),
   ("infinity_X", faultCall "%X" "inf", .percentFloatInfinity 88),
   ("named_nan", faultCall "%(x)d" "{'x': nan}", .percentFloatNaN 100),
   ("missing_name", faultCall "%(x)d" "{'y': nan}", .percentMissingKey [120]),
   ("earlier_unknown", faultCall "%q%d" "(0, inf)", .percentUnknown 113),
   ("nan_before_extra", faultCall "%d" "(nan, 0)", .percentFloatNaN 100),
   ("late_infinity", lateInfinity, .percentFloatInfinity 100),
   ("oversized", oversized, .sequenceSizeLimit 65537)]

public def percentFloatIntFixtures : List (String × String) :=
  [("shared", shared), ("radix", radix), ("raw", raw)] ++ failures.map fun (name, source, _) => (name, source)

private def observations (source : String) (expected : List (String × Lists.Value)) : Bool :=
  match runUtf8 source.toUTF8 with
  | .ok (.ok published state) =>
    state.iterators.isEmpty && expected.all fun (name, value) => published.exports.lookup name == some value
  | _ => false

#guard observations shared [
  ("zero", .string "0|0"), ("tiny", .string "0|0|0|0"), ("fractions", .string "3|-3|0|0|1|-1"),
  ("edge", .string "9223372036854774784|9223372036854775808|-9223372036854775808|-9223372036854777856"),
  ("wide", .string "18446744073709551616|-18446744073709551616"),
  ("largest", .string (toString (((2 : Nat) ^ 53 - 1) * 2 ^ 971))), ("named", .string "-2"),
  ("at_cap", .string (String.ofList (List.replicate 65532 'a') ++ "1234"))]
#guard observations radix [
  ("all", .string "-11|ff|-FF|0"), ("wide", .string "10000000000000000|-10000000000000000|1000000000000000000000"),
  ("named", .string "ABC")]
#guard observations raw [("out", Lists.Value.ofStringBytes #[195, 70, 70])]

#guard match runUtf8 shared.toUTF8 with
  | .ok (.ok published state) =>
    match published.exports.lookup "events" with
    | some (.list address) =>
      match state.heap[address]? with
      | some ⟨.list trace, true⟩ => trace == ([1, 2, 3, 4] : List Int).map (fun tag => .scalar (.int tag))
      | _ => false
    | _ => false
  | _ => false

private def checkFault (source : String) (expected : Error) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok (.list addr) := frame.bindingValue (globalSlot "events") | return false
  let some ⟨.list effects, false⟩ := frame.heap[addr]? | return false
  return reached.iterators == caller.iterators && effects == [.scalar (.int 1), .scalar (.int 2)] &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && error == expected

#guard failures.all fun (_, source, expected) => checkFault source expected

end Silmaril.Languages.Starlark.Frontend.Module
