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
zero = "%f" % 0.0
negzero = "%f" % -0.0
fraction = "%f" % 1.25
negative = "%f" % -2.875
tiny = "%f" % 5e-324
subnormal = "%f" % 2.225073858507201e-308
near_half = "%f" % 1.0000005
ties = "%f|%f|%f|%f" % (0.0078125, 0.0234375, -0.0078125, -0.0234375)
carry = "%f|%f" % (0.9999999, -5e-324)
power = "%f" % 1e20
largest = "%f" % 1.7976931348623157e308
integer = "%f" % 123456789012345678901234567890
table = {"x": 0.125}
def reached():
    table["x"] = note(2, -0.125)
    return table
named = note(1, "%(x)f") % reached()
at_cap = ("a"*65528 + "%f") % 1.25
modulo = -7.5 % 2.0 == 0.5
"#

private def special : String := r#"
inf = 1e308 * 1e308
nan = inf - inf
pos = "%f" % inf
neg = "%f" % -inf
nan_text = "%f" % nan
upper = "%F|%F|%F|%F" % (1.25, inf, -inf, nan)
"#

private def raw : String := r#"
lead = "é".elems()[0]
out = "".join([lead, "%f"]) % 1.25
"#

private def setupFault : String := setup ++ r#"
inf = 1e308 * 1e308
nan = inf - inf
"#

private def faultCall (template rhs : String) : String :=
  setupFault ++ "out = note(1, '" ++ template ++ "') % note(2, " ++ rhs ++ ")\n"

private def late : String :=
  setupFault ++ "zone = '" ++ String.singleton (Char.ofNat 0x200B) ++
    "'\nout = note(1, '%r%f') % note(2, (zone*10923, 'bad'))\n"

private def oversized : String := faultCall ("%f" ++ String.ofList (List.replicate 65529 'a')) "1.25"

private def coercionBoundary : String := r#"
max_value = (((1 << 53) - 1) << 500) << 471
overflow = (((1 << 500) << 500) << 24) - ((1 << 500) << 470)
finite = "%f" % max_value
round_down = "%f" % (overflow - 1)
up = "%f" % overflow
negative = "%f" % -(((1 << 500) << 500) << 100)
"#

private def failures : List (String × String × Error) :=
  [("bad_type", faultCall "%f" "True", .percentFloatType 102 (.scalar (.bool true))),
   ("bad_string", faultCall "%f" "'x'", .percentFloatType 102 (.string "x")),
   ("upper_type", faultCall "%F" "None", .percentFloatType 70 (.scalar .none)),
   ("missing", faultCall "%(x)f" "{}", .percentMissingKey [120]),
   ("no_arg", faultCall "%f" "()", .percentNotEnough),
   ("first_field", faultCall "%f%q" "('x', 0)", .percentFloatType 102 (.string "x")),
   ("oversized", oversized, .sequenceSizeLimit 65537),
   ("late", late, .percentFloatType 102 (.string "bad"))]

public def percentFloatDecimalFixtures : List (String × String) :=
  [("shared", shared), ("special", special), ("raw", raw), ("coercion", coercionBoundary)] ++
    failures.map fun (name, source, _) => (name, source)

private def observations (source : String) (expected : List (String × Lists.Value)) : Bool :=
  match runUtf8 source.toUTF8 with
  | .ok (.ok published state) =>
    state.iterators.isEmpty && expected.all fun (name, value) => published.exports.lookup name == some value
  | _ => false

private def maxFiniteText : String :=
  toString (((2 : Nat) ^ 53 - 1) * 2 ^ 971) ++ ".000000"

#guard observations shared [
  ("zero", .string "0.000000"), ("negzero", .string "-0.000000"),
  ("fraction", .string "1.250000"), ("negative", .string "-2.875000"),
  ("tiny", .string "0.000000"), ("subnormal", .string "0.000000"),
  ("near_half", .string "1.000001"), ("ties", .string "0.007812|0.023438|-0.007812|-0.023438"),
  ("carry", .string "1.000000|-0.000000"), ("power", .string "100000000000000000000.000000"),
  ("largest", .string maxFiniteText), ("integer", .string "123456789012345677877719597056.000000"),
  ("named", .string "-0.125000"), ("at_cap", .string (String.ofList (List.replicate 65528 'a') ++ "1.250000")),
  ("modulo", .scalar (.bool true))]
#guard observations special [
  ("pos", .string "+inf"), ("neg", .string "-inf"), ("nan_text", .string "nan"),
  ("upper", .string "%F|+inf|-inf|nan")]
#guard observations coercionBoundary [
  ("finite", .string maxFiniteText), ("round_down", .string maxFiniteText),
  ("up", .string "+inf"), ("negative", .string "-inf")]
#guard observations raw [("out", Lists.Value.ofStringBytes (#[195] ++ "1.250000".toUTF8.data))]
#guard match runUtf8 shared.toUTF8 with
  | .ok (.ok published state) =>
    match published.exports.lookup "events" with
    | some (.list address) =>
      match state.heap[address]? with
      | some ⟨.list trace, true⟩ => trace == [.scalar (.int 1), .scalar (.int 2)]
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
