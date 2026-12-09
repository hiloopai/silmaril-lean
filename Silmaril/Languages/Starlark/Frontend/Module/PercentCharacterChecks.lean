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

private def shared : String := setup ++ r#"
ascii = "%c" % 65
paired = note(1, "%c/%c") % note(2, ("é", "🙂"))
boundaries = "%c%c%c%c%c%c%c%c%c%c" % (0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF)
table = {"letter": "old", "point": 0x1F642}
def reached():
    table["letter"] = note(4, "é")
    return table
named = note(3, "%(letter)c:%(point)c") % reached()
replacement = "%c/%c" % ("�", 0xFFFD)
at_cap = ("a"*65532 + "%c") % 0x1F642
numeric = -7 % 3
"#

private def surrogate : String := r#"
out = "%c%c" % (0xD800, 0xDFFF)
"#

private def rawSetup : String := r#"
lead, tail = "é".elems()
"#

private def raw : String := rawSetup ++ r#"
single = "%c%c" % (lead, tail)
recovered = "%c" % "".join([lead, tail])
raw_template = "".join([tail, "%c"])
raw_result = raw_template % lead
raw_named = "".join(["%(", tail, ")c"]) % {tail: lead}
"#

private def faultCall (template rhs : String) : String :=
  setup ++ "out = note(1, '" ++ template ++ "') % note(2, " ++ rhs ++ ")\n"

private def rawFault (rhs : String) : String :=
  rawSetup ++ faultCall "%c" rhs

private def oversized : String :=
  setup ++ "out = note(1, 'a'*65533 + '%c') % note(2, 0x1F642)\n"

private def lateFault : String :=
  setup ++ "zone = '" ++ zone ++ "'\nout = note(1, '%r%c') % note(2, (zone*10923, 'ab'))\n"

private def floatCase : String := faultCall "%c" "65.0"

private def cases : List (String × String × Error) :=
  [("negative", faultCall "%c" "-1", .percentCharacterCode (-1)),
   ("past_max", faultCall "%c" "0x110000", .percentCharacterCode 0x110000),
   ("bignum", faultCall "%c" "18446744073709551616", .percentCharacterCode 18446744073709551616),
   ("bool", faultCall "%c" "True", .percentCharacterType (.scalar (.bool true))),
   ("empty", faultCall "%c" "''", .percentCharacterString),
   ("two_scalars", faultCall "%c" "'éa'", .percentCharacterString),
   ("two_raw_bytes", rawFault "\"\".join([tail, lead])", .percentCharacterString),
   ("scalar_with_raw_tail", rawFault "\"\".join(['�', lead])", .percentCharacterString),
   ("no_arg", faultCall "%c" "()", .percentNotEnough),
   ("extra_arg", faultCall "%c" "(65, 0)", .percentTooMany),
   ("missing_name", faultCall "%(x)c" "{}", .percentMissingKey [120]),
   ("named_type", faultCall "%(x)c" "{'x': None}", .percentCharacterType (.scalar .none)),
   ("oversized", oversized, .sequenceSizeLimit 65537),
   ("late_character", lateFault, .percentCharacterString),
   ("first_character", faultCall "%c%q" "('ab', 0)", .percentCharacterString)]

public def percentCharacterFixtures : List (String × String) :=
  [("shared", shared), ("surrogate", surrogate), ("raw", raw), ("float", floatCase)] ++
    cases.map fun (name, source, _) => (name, source)

private def observations (source : String) (expected : List (String × Lists.Value)) : Bool :=
  match runUtf8 source.toUTF8 with
  | .ok (.ok published state) =>
    state.iterators.isEmpty && expected.all fun (name, value) => published.exports.lookup name == some value
  | _ => false

#guard observations shared [
  ("ascii", .string "A"), ("paired", .string "é/🙂"), ("named", .string "é:🙂"),
  ("boundaries", .string (String.ofList ([0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF,
    0x10000, 0x10FFFF].map Char.ofNat))),
  ("replacement", .string "�/�"),
  ("at_cap", .string (String.ofList (List.replicate 65532 'a') ++ "🙂")),
  ("numeric", .scalar (.int 2))]
#guard observations surrogate [("out", .string "��")]
#guard observations raw [
  ("single", .string "��"), ("recovered", .string "é"), ("raw_named", .string "�"),
  ("raw_result", Lists.Value.ofStringBytes #[169, 239, 191, 189])]

#guard match runUtf8 shared.toUTF8 with
  | .ok (.ok published state) =>
    match published.exports.lookup "events" with
    | some (.list address) =>
      match state.heap[address]? with
      | some ⟨.list trace, true⟩ => trace == ([1, 2, 3, 4] : List Int).map (fun tag => .scalar (.int tag))
      | _ => false
    | _ => false
  | _ => false

private def checkFault (source : String) (check : Error → Bool) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok (.list addr) := frame.bindingValue (globalSlot "events") | return false
  let some ⟨.list effects, false⟩ := frame.heap[addr]? | return false
  return reached.iterators == caller.iterators && effects == [.scalar (.int 1), .scalar (.int 2)] &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && check error

#guard cases.all fun (_, source, expected) => checkFault source (· == expected)
#guard checkFault floatCase fun error =>
  match error with
  | .percentCharacterType (.scalar (.float _)) => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module
