module

public import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs
meta import Silmaril.Languages.Starlark.Frontend.Module.Loader.Defs

public section

namespace Silmaril.Languages.Starlark.Frontend.Module.IndentationChecks

private def layout : FileProfile := { indentation := .pinnedGo }

#guard Indentation.width .pinnedGo ['\t'] == some 8
#guard Indentation.width .pinnedGo ['\t', '\t'] == some 15
#guard Indentation.width .pinnedGo ['\t', ' ', '\t'] == some 15
#guard Indentation.width .pinnedGo (List.replicate 8 ' ' ++ ['\t']) == some 16

private def mixed := "#雪\r\ndef f():\r\n \tx = \"é\"\r\n        return x\r\nout = f()\r\n"

#guard match lexUtf8 mixed.toUTF8 with
  | .error ⟨.tabIndent, span⟩ => span == ⟨⟨16, 3, 1⟩, ⟨18, 3, 3⟩⟩
  | _ => false

#guard match lexUtf8WithIndentation .legacy .pinnedGo mixed.toUTF8 with
  | .ok tokens =>
    (tokens.filter (fun t => t.kind == .indent)).map Token.span == [⟨⟨16, 3, 1⟩, ⟨18, 3, 3⟩⟩] &&
    (tokens.find? (fun t => t.kind == .plainString "é")).map Token.span == some ⟨⟨22, 3, 7⟩, ⟨26, 3, 10⟩⟩ &&
    (tokens.filter (fun t => t.kind == .outdent)).map Token.span == [⟨⟨46, 5, 1⟩, ⟨46, 5, 1⟩⟩]
  | _ => false

#guard match runUtf8WithProfile layout mixed.toUTF8 with
  | .ok (.ok p _) => p.exports.lookup "out" == some (.string "é")
  | _ => false

private def mismatch := "def f():\n\tif True:\n\t\tx = 1\n \t @\nout = f()\n"

-- The width-9 dedent is diagnosed before the invalid '@' on the same line.
#guard match lexUtf8WithIndentation .legacy .pinnedGo mismatch.toUTF8 with
  | .error ⟨.mismatchedDedent 9, span⟩ => span.start.line == 4 && span.start.column == 1 && span.stop.column == 4
  | _ => false

#guard match lexUtf8WithIndentation .legacy .pinnedGo ("\tdef f():\n".toUTF8 ++ ⟨#[255]⟩) with
  | .error ⟨.invalidUtf8, span⟩ => span == ⟨⟨10, 2, 1⟩, ⟨11, 2, 2⟩⟩
  | _ => false

-- Blank/comment-only, continued, and mid-line tabs have no layout effect
-- under either policy. The legacy-accepted spanned tokens are identical.
private def nonLayout := "def f():\n \t# comment\n\t\n  return (\n\t1 + \\\n\t2\n \t)\nout\t= f()\n \t"
#guard match lexUtf8WithIndentation .legacy .pinnedGo nonLayout.toUTF8, lexUtf8 nonLayout.toUTF8 with
  | .ok go, .ok old => go == old
  | _, _ => false

-- Explicitly provision ordinary sources with mixed layout; no host involved.
private def graph : Array Loader.TextEntry := #[
  ⟨"def value():\n\tx = 3\n        return x\n".toUTF8, []⟩,
  ⟨"load(\"values.star\", \"value\")\nout = value()\n".toUTF8, [("values.star", 0)]⟩]

#guard match Loader.prepareWithProfile layout graph with
  | .ok prepared => match prepared.load 1 with
    | .ok p _ => p.exports == [("out", .scalar (.int 3))]
    | _ => false
  | _ => false

end Silmaril.Languages.Starlark.Frontend.Module.IndentationChecks
