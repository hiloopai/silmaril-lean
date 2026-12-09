module

import Silmaril.Formats.Xml.Sax.Thms

/-! # Structural checks without a tokenizer -/

namespace Silmaril.Formats.Xml.Sax

private def k : Key := ⟨⟨some "p", "r"⟩, ⟨some "urn:a", "r"⟩⟩
private def t : Tag := ⟨k, [⟨some "p", "urn:a"⟩], []⟩
private def rebound : Key := { k with name := ⟨some "urn:b", "r"⟩ }
private def aliasKey : Key := { k with qname := ⟨some "q", "r"⟩ }

example : check .before [.start t, .stop rebound] = .error (.mismatch k rebound) := rfl
example : check .before [.start t, .stop aliasKey] = .error (.mismatch k aliasKey) := rfl
example : check .fragment [.stop k] = .error (.strayStop k) := rfl
example : check .before [.start t] = .error (.unclosed k) := rfl
example : check .before [.leaf (.pi "x" "")] = .error .missingRoot := rfl
example : check .before [.start t, .stop k, .start t] = .error .extraRoot := rfl
example : check .before [.leaf (.text " ")] = .error .outsideText := rfl

example : readFragment [.leaf (.text ""), .leaf (.text "a"), .leaf (.cdata "b")] =
    .ok [.text "", .text "a", .cdata "b"] := rfl

example (decl : XmlDecl) (dt : Doctype) (children : List Node) :
    let d : Document := ⟨some decl, some dt, [.comment "pre"], t.element children, [.pi "end" ""]⟩
    read (emit d) = .ok d := by
  exact read_emit ⟨rfl, rfl⟩

end Silmaril.Formats.Xml.Sax
