module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Modules (globalSlot)
open Functions.Builtins (quoteString)

private def zone : String := String.singleton (Char.ofNat 0x200B)

private def boundaryText : String :=
  String.ofList ([0x20, 0xA0, 0xAD, 0x301, 0x2028, 0xE000, 0xFFFD, 0xFFFF,
    0x10000, 0x1F600, 0x10FFFF].map Char.ofNat)

private def success : String := "zone = '" ++ zone ++ "'\nboundary = '" ++ boundaryText ++ "'\n" ++ r#"
lead, tail = "é".elems()
mixed = "".join([tail, "A", lead, tail, "�", lead, "😀", tail])
def saved_quote(template):
    saved = template.format
    template = "different"
    return saved(x=mixed)
quoted = "{!r}".format(boundary)
raw = saved_quote("{x!r}")
reassembled = "{!r}".format("".join([lead, tail]))
raw_template = tail.join(["", "{!r}"])
raw_output = raw_template.format(lead)
empty = "{!r}".format("")
at_cap = "{!r}xy".format(zone*10922)
"#

private def arguments : String := "zone = '" ++ zone ++ "'\n" ++ r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
"#

private def size : String := arguments ++ "out = note(1, '{!r}').format(note(2, zone*10923))\n"
private def priority : String :=
  arguments ++ "out = note(1, '{!r}{missing!a:4}').format(note(2, zone*10923), x=note(3, 0))\n"

public def stringQuoteFixtures : List (String × String) :=
  [("quote-results", success), ("quote-size", size), ("quote-priority", priority)]

#guard match runUtf8 success.toUTF8 with
  | .ok (.ok published reached) =>
    let find (name : String) := published.exports.lookup name
    let cap := "\"" ++ String.join (List.replicate 10922 r#"\u200b"#) ++ "\"xy"
    reached.iterators.isEmpty &&
      find "quoted" == some (.string r#"" \u00a0\u00ad́\u2028\ue000�\uffff𐀀😀\U0010ffff""#) &&
      find "raw" == some (.string r#""\xa9Aé�\xc3😀\xa9""#) &&
      find "reassembled" == some (.string r#""é""#) &&
      (find "raw_output" >>= Value.stringBytes?) == some (#[169] ++ r#""\xc3""#.toUTF8.data) &&
      find "empty" == some (.string r#""""#) &&
      find "at_cap" == some (.string cap)
  | _ => false

private def fault (source : String) (trace : List Int) (expected : Error) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok (.list addr) := frame.bindingValue (globalSlot "events") | return false
  let some ⟨.list effects, false⟩ := frame.heap[addr]? | return false
  return reached.iterators == caller.iterators && error == expected &&
    effects == trace.map (fun n => .scalar (.int n)) &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone

#guard fault size [1, 2] (.sequenceSizeLimit 65540)
#guard fault priority [1, 2, 3] (.formatMissingKeyword "missing".toUTF8.data.toList)

-- Valid encoding of U+FFFD, overlong forms, a surrogate encoding and a truncated four-byte prefix.
#guard (quoteString ⟨#[239, 191, 189, 192, 175, 237, 160, 128, 240, 159, 65]⟩).toOption ==
  some r#""�\xc0\xaf\xed\xa0\x80\xf0\x9fA""#.toUTF8.data

-- ASCII hex and named escapes, and byte versus Unicode escape for equal numeric values.
#guard (quoteString ⟨#[0, 7, 8, 9, 10, 11, 12, 13, 31, 34, 92, 127, 128, 194, 128]⟩).toOption ==
  some r#""\x00\a\b\t\n\v\f\r\x1f\"\\\x7f\x80\u0080""#.toUTF8.data

end Silmaril.Languages.Starlark.Frontend.Module
