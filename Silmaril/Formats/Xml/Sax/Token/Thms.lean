module

public import Silmaril.Formats.Xml.Sax.Token.Defs
public import Silmaril.Formats.Xml.Codec.Thms
import Silmaril.Proofs.Formats.Xml.Sax.Token

/-! # Namespace conformance at the normalized token boundary -/

public section

namespace Silmaril.Formats.Xml.Sax

theorem resolveElement_eq (fuel off : Nat) (scope : Scope) (n : String)
    (as : List (String × String)) (kids : List RawNode) :
    resolveElement (fuel + 1) scope (.element off n as kids) = (do
      let tag ← resolveTag scope off n as
      let xs ← resolveChildren fuel (tag.scope scope) kids
      return some (tag.element xs)) :=
  Proofs.Formats.Xml.Sax.resolveElement_eq fuel off scope n as kids

theorem consumeMany_append (stack : List Frame) (xs ys : List Token) :
    consumeMany stack (xs ++ ys) = (do
      let (mid, left) ← consumeMany stack xs
      let (last, right) ← consumeMany mid ys
      return (last, left ++ right)) :=
  Proofs.Formats.Xml.Sax.consumeMany_append stack xs ys

theorem consume_raw {fuel : Nat} {stack : List Frame} {ns : List RawNode} {xs : List Node}
    (h : resolveChildren fuel (currentScope stack) ns = .ok xs) :
    consumeMany stack (rawTokens ns) = .ok (stack, emitFragment xs) :=
  Proofs.Formats.Xml.Sax.consume_raw h

theorem parseChars_tokens {cs : List Char} {lim : Limits} {d : Document}
    (h : parseChars cs lim = .ok d) :
    RawAgreement cs lim d :=
  Proofs.Formats.Xml.Sax.parseChars_tokens h

theorem text_tokens {s : String} {d : Document} (h : Codec.documentText s d) :
    RawAgreement (normalizeLineEnds s.toList) {} d := by
  change (parseChars _).toOption = some d at h
  cases hp : parseChars (normalizeLineEnds s.toList) <;> simp [hp, Except.toOption] at h
  subst d; exact parseChars_tokens hp

theorem bytes_tokens {b : Bytes} {d : Document} (h : Codec.documentBytes b d) :
    ∃ s, Codec.decodeText? b = some s ∧ RawAgreement (normalizeLineEnds s.toList) {} d := by
  obtain ⟨s, hs, hd⟩ := (Codec.parse?_eq_some_iff b d).mp h
  exact ⟨s, hs, text_tokens hd⟩

end Silmaril.Formats.Xml.Sax
