module

import Silmaril.Formats.Xml.Sax.Token.Thms

/-! # Resolution at individual tag boundaries -/

namespace Silmaril.Formats.Xml.Sax

private def keys (ts : List Token) : Option (List (Option String)) :=
  (consumeMany [] ts).toOption.map fun (_, es) => es.map fun
    | .start t => t.key.name.ns
    | .stop k => k.name.ns
    | .leaf _ => none

-- A nested binding shadows the outer URI only until the matching close.
example : keys [.start 0 "p:a" [("xmlns:p", "x")], .start 1 "p:b" [("xmlns:p", "y")],
    .stop 2 "p:b", .start 3 "p:c" [], .stop 4 "p:c", .stop 5 "p:a"] =
    some [some "x", some "y", some "y", some "x", some "x", some "x"] := by decide +kernel

example : keys [.start 0 "p:a" [("xmlns:p", "x"), ("xmlns:q", "x")], .stop 1 "q:a"] =
    none := by decide +kernel

example : (resolveTag initialScope 0 "a" [("xmlns", "x"), ("k", "v")]).toOption =
    some ⟨⟨⟨none, "a"⟩, ⟨some "x", "a"⟩⟩, [⟨none, "x"⟩],
      [⟨⟨none, "k"⟩, ⟨none, "k"⟩, "v"⟩]⟩ := by decide +kernel

end Silmaril.Formats.Xml.Sax
