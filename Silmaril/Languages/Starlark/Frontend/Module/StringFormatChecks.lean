module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Defs

namespace Silmaril.Languages.Starlark.Frontend.Module

open Lists
open Functions.Builtins (formatQuery)
open Modules (globalSlot)

private def shared : String := r#"
events = []

def note(tag, value):
    events.append(tag)
    return value

def saved_format(template):
    saved = template.format
    template = "different"
    return saved(note(1, "é"), x=note(2, "雪"), *note(3, [True]), **note(4, {"y": None}))

saved = saved_format("a{x}b{}c{}d{y}")
manual = "{{{1}}} {0} {01}".format(-23, "🙂", 99)
scalar = "{} {!s} {!r} {:}".format(None, True, -12, "é")
empty = "".format(1, unused=False)
exact = "{}".format("a"*65536)
"#

private def quoteSource : String := r#"
out = "{!r}".format('a"b')
"#

private def goFields : String := r#"
dotted = "{a.b}".format(**{"a.b": "literal"})
wrap = "{18446744073709551616}".format("wrapped")
negative = "{9223372036854775808}".format(**{"9223372036854775808": "named"})
escaped = "{x:!s}".format(**{"x:": "bang-first"})
"#

private def raw : String := r#"
lead, tail = "é".elems()
reassembled = "{}{!s}".format(lead, tail)
mixed = "A{0}{1}雪{0}".format(lead, tail)
invalid = "{}Z".format(lead)
def saved_raw(template):
    saved = template.format
    template = "other"
    return saved(tail)
recovered = saved_raw("".join([lead, "{}"]))
raw_keyword = "{x}".format(x=tail)
ok = type(invalid) == "string" and len(invalid) == 2 and len(recovered) == 2
"#

private def setup : String := r#"
events = []
def note(tag, value):
    events.append(tag)
    return value
"#

private def onCall (template : String) (args : String := "note(2, 'value')") : String :=
  setup ++ "out = note(1, '" ++ template ++ "').format(" ++ args ++ ")\n"

private def priority : String :=
  onCall "{missing!a:10} }" "note(2, 'é'), x=note(3, None), *note(4, []), **note(5, {})"

private def tooLarge : String := onCall "{}z" "note(2, 'a'*65536)"
private def lateError : String := onCall "{}z{missing}" "note(2, 'a'*65536)"
private def unicodeRepr : String := onCall "{!r}" "note(2, 'é')"

private def faults : List (String × String × Error) :=
  [("auto_then_manual", onCall "{}{0}", .formatManualAfterAutomatic),
   ("manual_then_auto", onCall "{0}{}", .formatAutomaticAfterManual),
   ("index", onCall "{1!a:4}", .formatIndex 1),
   ("nonempty_spec", onCall "{!s:.4}", .formatSpec ".4".toUTF8.data.toList),
   ("spec", onCall "{!a:4}", .formatSpec "4".toUTF8.data.toList),
   ("ascii_conversion", onCall "{!a}", .formatConversion "a".toUTF8.data.toList),
   ("empty_conversion", onCall "{!}", .formatConversion []),
   ("attribute", onCall "{x.y[0]}" "x=note(2, [])", .formatAttribute "x.y[0]".toUTF8.data.toList),
   ("element", onCall "{x[0]}" "x=note(2, ['first'])", .formatElement "x[0]".toUTF8.data.toList),
   ("nested", onCall "{x{y}}", .formatNested),
   ("unmatched_open", onCall "a{", .formatUnmatchedOpen),
   ("single_close", onCall "a}{x}", .formatSingleClose),
   ("too_large", tooLarge, .sequenceSizeLimit 65537),
   ("late_error", lateError, .formatMissingKeyword "missing".toUTF8.data.toList),
   ("spread", onCall "}" "*note(2, 0)", .invalidStar)]

private def aggregate : String := onCall "{}" "note(2, [None])"

public def stringFormatFixtures : List (String × String) :=
  [("shared", shared), ("quote", quoteSource), ("go_fields", goFields), ("raw", raw),
    ("priority", priority), ("aggregate", aggregate), ("unicode_repr", unicodeRepr)] ++
    faults.map fun (name, source, _) => (name, source)

private def outputs (source : String) (expected : List (String × Lists.Value)) : Bool :=
  match runUtf8 source.toUTF8 with
  | .ok (.ok published reached) =>
    reached.iterators.isEmpty && expected.all (fun (name, value) => published.exports.lookup name == some value)
  | _ => false

#guard outputs shared [
  ("saved", .string "a雪bécTruedNone"), ("manual", .string "{🙂} -23 🙂"),
  ("scalar", .string "None True -12 é"), ("empty", .string ""),
  ("exact", .string (String.ofList (List.replicate 65536 'a')))]
#guard match runUtf8 shared.toUTF8 with
  | .ok (.ok published reached) =>
    match published.exports.lookup "events" with
    | some (.list address) =>
      match reached.heap[address]? with
      | some ⟨.list effects, true⟩ => effects == ([1,2,3,4] : List Int).map (fun n => .scalar (.int n))
      | _ => false
    | _ => false
  | _ => false
#guard outputs unicodeRepr [("out", .string r#""é""#)]
#guard outputs quoteSource [("out", .string r#""a\"b""#)]
#guard outputs goFields [
  ("dotted", .string "literal"), ("wrap", .string "wrapped"),
  ("negative", .string "named"), ("escaped", .string "bang-first")]
#guard (formatQuery #[] "{!r}".toUTF8.data ⟨[.string "\t\n\"\\"], []⟩).toOption ==
  some (.string r#""\t\n\"\\""#)
#guard outputs raw [
  ("reassembled", .string "é"), ("mixed", Lists.Value.ofStringBytes ("Aé雪".toUTF8.data ++ #[195])),
  ("invalid", Lists.Value.ofStringBytes #[195,90]), ("recovered", .string "é"),
  ("raw_keyword", Lists.Value.ofStringBytes #[169]), ("ok", .scalar (.bool true))]

private def checksFault (source : String) (trace : List Int) (check : Error → State → Bool) : Bool := Id.run do
  let .ok parsed := parseUtf8 source.toUTF8 | return false
  let .ok resolved := Modules.Resolve.resolve parsed.toCommands | return false
  let caller : State := { iterators := [91] }
  let .error (.runtime error) reached :=
    Modules.initializeModule resolved.program (fun _ => none) resolved.source caller | return false
  let frame := { reached with slots := (Modules.enter resolved.source caller).slots }
  let .ok (.list addr) := frame.bindingValue (globalSlot "events") | return false
  let some ⟨.list effects, false⟩ := frame.heap[addr]? | return false
  return reached.iterators == caller.iterators &&
    effects == trace.map (fun n => .scalar (.int n)) &&
    (frame.bindingValue (globalSlot "out")).toOption.isNone && check error frame

#guard faults.all fun (_, source, expected) => checksFault source [1,2] fun error _ => error == expected

#guard checksFault priority [1,2,3,4,5] fun error _ =>
  error == .formatMissingKeyword "missing".toUTF8.data.toList

#guard outputs aggregate [("out", .string "[None]")]

end Silmaril.Languages.Starlark.Frontend.Module
