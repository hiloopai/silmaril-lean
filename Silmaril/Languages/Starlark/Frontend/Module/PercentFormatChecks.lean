module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Modules (globalSlot)

private def zone : String := String.singleton (Char.ofNat 0x200B)

private def setup : String := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
"#

private def shared : String := setup ++ "zone = '" ++ zone ++ "'\n" ++ r#"
single = "%s" % "é"
multiple = note(1, "a=%s n=%d i=%i o=%o x=%x X=%X %% %r") % note(2, ("雪", -10, 12, -9, -255, 255, None))
big = "%x" % 18446744073709551616
empty = "%%" % ()
scalar = "%s" % True
table = {"name": "old", "n": 4}
def reached():
    table["name"] = note(4, "雪")
    return table
mapped = note(3, "%(name)s %(n)d %(name)s") % reached()
unused_map = "%%" % table
num = -7 % 3
float_mod = -7.5 % 2.0 == 0.5
at_cap = "aa%r" % (zone*10922)
"#

private def quotes : String := r#"
out = "%r" % 'é'
"#

private def mappedPercent : String := "out = '%(x)%' % {'x': 0}\n"

private def raw : String := r#"
lead, tail = "é".elems()
reassembled = "%s%s" % (lead, tail)
raw = "%sZ" % lead
quoted = "%r" % raw
raw_template = "".join([tail, "%s"])
from_template = raw_template % lead
by_raw_key = "".join(["%(", tail, ")s"]) % {tail: lead}
ok = type(raw) == "string" and len(raw) == 2
"#

private def faultCall (template rhs : String) : String :=
  setup ++ "out = note(1, '" ++ template ++ "') % note(2, " ++ rhs ++ ")\n"

private def oversize : String :=
  setup ++ "zone = '" ++ zone ++ "'\nout = note(1, '%r') % note(2, zone*10923)\n"

private def lateUnknown : String :=
  setup ++ "zone = '" ++ zone ++ "'\nout = note(1, '%r%q') % note(2, (zone*10923, 0))\n"

private def leftFault : String := setup ++ "out = ('%s' % note(1, ())) % note(2, 0)\n"

private def cases : List (String × String × Error) :=
  [("empty_old", faultCall "%" "()", .percentNotEnough),
   ("incomplete", faultCall "%" "0", .percentIncomplete),
   ("unknown_missing", faultCall "%q" "()", .percentNotEnough),
   ("unknown", faultCall "%q" "0", .percentUnknown 113),
   ("width", faultCall "%03d" "7", .percentUnknown 48),
   ("flags", faultCall "%+d" "7", .percentUnknown 43),
   ("literal_extra", faultCall "%%" "0", .percentTooMany),
   ("tuple_extra", faultCall "%s" "(1, 2)", .percentTooMany),
   ("incomplete_key", faultCall "%(x" "0", .percentIncompleteKey),
   ("mapping_type", faultCall "%(x)q" "0", .percentMapping),
   ("missing_key", faultCall "%(x)q" "{}", .percentMissingKey [120]),
   ("key_without_conversion", faultCall "%(x)" "{'x': 1}", .percentIncomplete),
   ("mapping_advances", faultCall "%(x)d %s" "{'x': 1}", .percentNotEnough),
   ("integer_bool", faultCall "%d" "True", .percentIntegerType 100 (.scalar (.bool true))),
   ("oversize", oversize, .sequenceSizeLimit 65540),
   ("late_unknown", lateUnknown, .percentUnknown 113)]

private def decimal : String := faultCall "%f" "2"

private def character : String := faultCall "%c" "65"

private def aggregate : String := faultCall "%s" "((1, 2),)"

public def percentFormatFixtures : List (String × String) :=
  [("shared", shared), ("quotes", quotes), ("mapped_percent", mappedPercent),
    ("raw", raw), ("left_fault", leftFault), ("aggregate", aggregate), ("char_conversion", character), ("float_conversion", decimal)] ++
    cases.map fun (name, source, _) => (name, source)

private def observations (source : String) (checks : List (String × Lists.Value)) : Bool :=
  match runUtf8 source.toUTF8 with
  | .ok (.ok published reached) =>
    reached.iterators.isEmpty && checks.all fun (name, value) => published.exports.lookup name == some value
  | _ => false

#guard observations shared [
  ("single", .string "é"), ("multiple", .string "a=雪 n=-10 i=12 o=-11 x=-ff X=FF % None"),
  ("big", .string "10000000000000000"), ("empty", .string "%"), ("scalar", .string "True"),
  ("mapped", .string "雪 4 雪"), ("unused_map", .string "%"), ("num", .scalar (.int 2)),
  ("float_mod", .scalar (.bool true)),
  ("at_cap", .string ("aa\"" ++ String.join (List.replicate 10922 r#"\u200b"#) ++ "\""))]
#guard observations decimal [("out", .string "2.000000")]
#guard observations character [("out", .string "A")]
#guard observations quotes [("out", .string r#""é""#)]
#guard observations mappedPercent [("out", .string "%")]
#guard observations raw [
  ("reassembled", .string "é"), ("raw", Lists.Value.ofStringBytes #[195, 90]),
  ("quoted", .string r#""\xc3Z""#), ("from_template", Lists.Value.ofStringBytes #[169, 195]),
  ("by_raw_key", Lists.Value.ofStringBytes #[195]), ("ok", .scalar (.bool true))]

#guard match runUtf8 shared.toUTF8 with
  | .ok (.ok published state) =>
    match published.exports.lookup "events" with
    | some (.list address) =>
      match state.heap[address]? with
      | some ⟨.list trace, true⟩ => trace == ([1, 2, 3, 4] : List Int).map (fun tag => .scalar (.int tag))
      | _ => false
    | _ => false
  | _ => false

private def checkFault (source : String) (trace : List Int) (check : Error → State → Bool) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok (.list addr) := frame.bindingValue (globalSlot "events") | return false
  let some ⟨.list effects, false⟩ := frame.heap[addr]? | return false
  return reached.iterators == caller.iterators && effects == trace.map (fun n => .scalar (.int n)) &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && check error frame

#guard cases.all fun (_, source, expected) => checkFault source [1, 2] fun error _ => error == expected
#guard checkFault leftFault [1] fun error _ => error == .percentNotEnough
#guard checkFault aggregate [1, 2] fun error frame =>
  match error with
  | .formatValue (.tuple address) false =>
    match frame.heap.tupleFields address with
    | .ok [.scalar (.int 1), .scalar (.int 2)] => true
    | _ => false
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module
