module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.QuotedDefaultChecks

open Lists Functions Modules

private def withDefaults : FileProfile := ⟨.pinnedGo, .pinnedGo, true⟩
private def spanned := "#雪\r\ndef f(x = \"é\\x00\", *, y=b\"\\xff\"):\r\n\treturn x\r\n"

#guard match parseFileUtf8WithProfile withDefaults spanned.toUTF8 with
  | .error ⟨.unsupported .quotedLiteral, s⟩ => s == ⟨⟨16, 2, 11⟩, ⟨24, 2, 18⟩⟩
  | _ => false

#guard match parseFileUtf8WithQuotedDefaults withDefaults spanned.toUTF8 with
  | .ok [⟨_, .define fn⟩] =>
    match fn.parameters, fn.keywordOnly.map LocatedKeywordOnly.parameters with
    | [⟨p, "x", some (.string x text), _⟩], some [⟨_, "y", some (.bytes y bytes), _⟩] =>
      p == ⟨⟨12, 2, 7⟩, ⟨24, 2, 18⟩⟩ && x == ⟨⟨16, 2, 11⟩, ⟨24, 2, 18⟩⟩ &&
        y == ⟨⟨31, 2, 25⟩, ⟨38, 2, 32⟩⟩ && text.toUTF8.data == #[195, 169, 0] && bytes == #[255]
    | _, _ => false
  | _ => false

private def binds := r#"events = []
def mark(tag, value): events.append(tag); return value
def f(a = mark(1, 10), b = "é\x00", *rest, need, c = b"\xff", d = mark(2, 20), **extra):
  return (a, b, need, c, d, rest, extra)
one = f(need = 3)
two = f(11, "override", 9, need = 4, c = b"", d = 21, tag = 5)
"#

#guard match runUtf8WithQuotedDefaults withDefaults binds.toUTF8 with
  | .ok (.ok p state) => Id.run do
    let some (.function address) := p.exports.lookup "f" | return false
    let .ok closure _ := getClosure address state | return false
    let render := fun name => do
      let v ← p.exports.lookup name
      let reprValue ← (Builtins.stringRenderIn state.heap .repr v).toOption
      String.fromUTF8? ⟨← reprValue.stringBytes?⟩
    let some (.tuple address) := p.exports.lookup "one" | return false
    let .ok values _ := tupleElements address state | return false
    let some (.tuple address) := p.exports.lookup "two" | return false
    let .ok overrides _ := tupleElements address state | return false
    return closure.defaults == [(fileSlot "a", .scalar (.int 10)), (fileSlot "b", .string "é\x00"),
      (fileSlot "c", .bytes #[255]), (fileSlot "d", .scalar (.int 20))] &&
      render "events" == some "[1, 2]" && values.take 5 ==
        [.scalar (.int 10), .string "é\x00", .scalar (.int 3), .bytes #[255], .scalar (.int 20)] &&
      overrides.take 5 == [.scalar (.int 11), .string "override", .scalar (.int 4), .bytes #[], .scalar (.int 21)]
  | _ => false

#guard match runUtf8WithQuotedDefaults withDefaults (binds ++ "out = f()\n").toUTF8 with
  | .ok (.error (.runtime (.namedMissingArguments _ ["need"])) _) => true
  | _ => false

private def diagnose (s : String) : Option DiagnosticKind :=
  match parseFileUtf8WithQuotedDefaults withDefaults s.toUTF8 with
  | .ok _ => none
  | .error d => some d.kind

#guard diagnose "def f(x=\"a\", *, x=\"b\"): pass\n" == some (.duplicateParameter "x")
#guard diagnose "def f(x=\"a\" + \"b\"): pass\n" == some (.unsupported .quotedLiteral)
#guard diagnose "def f(x=g('for')): pass\n" == some (.unsupported .callArguments)
#guard diagnose "load(\"\\x61\", \"x\")\ndef f(x=\"a\"): pass\n" == some (.unsupported .quotedLiteral)
#guard match diagnose "def f(x=\"a\", *, x=\"\\q\"): pass\n" with
  | some (.invalidQuotedEscape _) => true -- whole-source lexing still precedes header validation
  | _ => false

private def graph : Array Loader.TextEntry := #[
  ⟨"def exported(*, kw=r\"\\n\"): return kw\n".toUTF8, []⟩,
  ⟨"load(\"user-supplied.star\", \"exported\")\nout = exported()\n".toUTF8, [("user-supplied.star", 0)]⟩]

#guard match Loader.prepareWithQuotedDefaults withDefaults graph with
  | .ok prepared => match prepared.load 1 with
    | .ok p _ => p.exports.lookup "out" == some (.string "\\n")
    | .error .. => false
  | .error .. => false

end Silmaril.Languages.Starlark.Frontend.Module.QuotedDefaultChecks
