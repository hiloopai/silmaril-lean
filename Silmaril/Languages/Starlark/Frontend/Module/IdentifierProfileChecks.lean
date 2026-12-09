module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.IdentifierProfileChecks

open Lists

#guard !isAsciiIdentifier "assert" && isAsciiIdentifierWith .pinnedGo "assert"
#guard isAsciiIdentifier "assertion" && isAsciiIdentifierWith .pinnedGo "assertion"
#guard !isAsciiIdentifierWith .pinnedGo "while" && !isAsciiIdentifierWith .pinnedGo "class" &&
  !isAsciiIdentifierWith .pinnedGo "if" && !isAsciiIdentifierWith .pinnedGo "assért"

#guard match lexUtf8With .pinnedGo "#雪\r\nassert = 1\n".toUTF8 with
  | .ok (⟨.name "assert", span⟩ :: _) =>
    span == ⟨⟨6, 2, 1⟩, ⟨12, 2, 7⟩⟩
  | _ => false

#guard match lexUtf8 "#雪\r\nassert = 1\n".toUTF8 with
  | .error ⟨.reservedWord "assert", span⟩ => span == ⟨⟨6, 2, 1⟩, ⟨12, 2, 7⟩⟩
  | _ => false

#guard match lexUtf8With .pinnedGo ⟨#[255]⟩ with
  | .error ⟨.invalidUtf8, span⟩ => span == ⟨⟨0, 1, 1⟩, ⟨1, 1, 2⟩⟩
  | _ => false

#guard (parseModuleUtf8With .pinnedGo "assert = 2".toUTF8).isOk
#guard (parseFunctionUtf8With .pinnedGo "def f(assert):\n  return assert\n".toUTF8).isOk

private def bindings : String := r#"assert = 3
def pick(assert, fallback=4): return assert + fallback
out = pick(assert=assert)
"#

#guard match runUtf8With .pinnedGo bindings.toUTF8 with
  | .ok (.ok published _) => published.exports.lookup "out" == some (.scalar (.int 7))
  | _ => false

-- An unrelated explicitly supplied producer, not an assertion implementation.
private def producer : String := "answer = 7\nassert = 11\n"
private def consumer : String := r#"load("values.star", assert="answer", via="assert")
out = assert + via
"#
private def graph : Array Loader.TextEntry := #[⟨producer.toUTF8, []⟩,
  ⟨consumer.toUTF8, [("values.star", 0)]⟩]

#guard match parseFileUtf8With .pinnedGo consumer.toUTF8 with
  | .ok (⟨_, .load label [first, second]⟩ :: _) =>
    label.text == "values.star" && first.localName.text == "assert" && first.exported.text == "answer" &&
    second.localName.text == "via" && second.exported.text == "assert" &&
    first.localName.span.start.byte == 20 && first.localName.span.stop.byte == 26 &&
    second.exported.span.start.byte == 41 && second.exported.span.stop.byte == 49
  | _ => false

#guard match parseFileUtf8 "load(\"values.star\", via=\"assert\")\n".toUTF8 with
  | .error ⟨.invalidImportName "assert", _⟩ => true
  | _ => false

#guard match parseFileUtf8With .pinnedGo "def f(assert, assert):\n  return assert\n".toUTF8 with
  | .error ⟨.duplicateParameter "assert", span⟩ => span == ⟨⟨14, 1, 15⟩, ⟨20, 1, 21⟩⟩
  | _ => false

#guard match Loader.loadUtf8With .pinnedGo graph 1 with
  | .ok (.ok published _) => published.exports == [("out", .scalar (.int 18))]
  | _ => false

#guard match runUtf8With .pinnedGo consumer.toUTF8 with
  | .ok (.error (.unavailableModule "values.star") _) => true
  | _ => false

#guard match parseFileUtf8With .pinnedGo "load(\"values.star\", \"if\")\n".toUTF8 with
  | .error ⟨.invalidImportName "if", _⟩ => true
  | _ => false

#guard match runUtf8With .pinnedGo "load(\"values.star\", \"_private\")\n".toUTF8 with
  | .error (.validation (.validation (.privateImport "_private"))) => true
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.IdentifierProfileChecks
