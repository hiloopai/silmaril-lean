module

public import Silmaril.Markup.Compare.Portable.Document.Defs
public import Silmaril.Markup.Compare.Portable.Thms
import Silmaril.Proofs.Markup.Compare.Portable.Document.Agree

/-! # XML, XHTML and the browser agree on portable documents

For every `Payload ts`, on the bytes `serializeDocument ts`:

* the XML parser (`Xml.parse?`, the bytes endpoint of both `xmlRel` and
  `Xhtml.bytesRelation`) returns `xmlDocument ts`: every element is in the XHTML
  namespace, the root keeps its default namespace declaration, and no element has
  attributes;
* the XHTML profile (`Xhtml.documentValid`) accepts that document;
* the modelled browser parser in document mode returns `browserDocument ts`;
* all three project to `documentPlain ts`, so the bytes are supported by
  `documentMeet` with that single result, and `browserComparison .document`
  reports `.agree`.

The payload is also a `Fragment`, and the `body` of `documentPlain ts` holds
the fragment results: `plainList ts`, the single result of `fragmentMeet "body"`
on the payload's own bytes `serialize ts`.

Membership (`Payload`) is decided from the tree alone. The proofs follow the
parsers' own code: XML decoding, line-end normalization, the raw pass and its
depth limit, and namespace processing with its fuel; and the browser's UTF-8
decoding, newline preprocessing, tokenizer, insertion modes and node arena. This
is agreement on this syntax-defined family only, not a conformance claim for
either parser. -/

public section

namespace Silmaril.Markup.Compare.Portable

open Silmaril.Markup.Compare
open Silmaril.Formats.Parser
open Silmaril.Formats.Xml.Adapter

variable {ts : List Tree}

theorem xml_parse?_serializeDocument (h : Payload ts) :
    Silmaril.Formats.Xml.parse? (serializeDocument ts) = some (xmlDocument ts) :=
  Proofs.Markup.Compare.Portable.Document.parse?_serializeDocument h

theorem xhtml_documentValid (h : Payload ts) :
    Silmaril.Formats.Xhtml.documentValid (xmlDocument ts) = true :=
  Proofs.Markup.Compare.Portable.Document.documentValid_xmlDocument h

/-- The XHTML bytes relation relates the bytes to exactly `xmlDocument ts`. -/
theorem xhtmlRel_serializeDocument_iff (h : Payload ts) (d : Silmaril.Formats.Xml.Document) :
    xhtmlRel (serializeDocument ts) d ↔ d = xmlDocument ts := by
  constructor
  · rintro ⟨t, ht, rfl, _⟩
    change Silmaril.Formats.Xml.parse? (serializeDocument ts) = some t at ht
    rw [xml_parse?_serializeDocument h] at ht
    exact (Option.some.inj ht).symm
  · rintro rfl
    exact ⟨_, xml_parse?_serializeDocument h, rfl, xhtml_documentValid h⟩

theorem browser_parseBytes_serializeDocument (h : Payload ts) :
    Silmaril.Parse.Html.Browser.parseBytes .document (serializeDocument ts).toByteArray =
      .parsed (browserDocument ts) :=
  Proofs.Markup.Compare.Portable.Document.parseBytes_serializeDocument h

theorem xmlProj_eq (ts : List Tree) : xmlProj (xmlDocument ts) = documentPlain ts :=
  Proofs.Markup.Compare.Portable.Document.xmlProj_xmlDocument ts

theorem browserProj_document_eq (ts : List Tree) :
    browserProj (browserDocument ts) = documentPlain ts :=
  Proofs.Markup.Compare.Portable.Document.browserProj_browserDocument ts

theorem xmlCommon_serializeDocument (h : Payload ts) :
    xmlCommon (serializeDocument ts) (documentPlain ts) :=
  Proofs.Markup.Compare.Portable.Document.xmlCommon_serializeDocument h

theorem xhtmlCommon_serializeDocument (h : Payload ts) :
    xhtmlCommon (serializeDocument ts) (documentPlain ts) :=
  Proofs.Markup.Compare.Portable.Document.xhtmlCommon_serializeDocument h

theorem browserDocumentCommon_serializeDocument (h : Payload ts) :
    browserDocumentCommon (serializeDocument ts) (documentPlain ts) :=
  Proofs.Markup.Compare.Portable.Document.browserDocumentCommon_serializeDocument h

/-- The document meet has exactly one result on a portable document: the
shared plain tree. -/
theorem documentMeet_serializeDocument_iff (h : Payload ts) (result : List Plain) :
    documentMeet (serializeDocument ts) result ↔ result = documentPlain ts :=
  Proofs.Markup.Compare.Portable.Document.documentMeet_serializeDocument_iff h result

theorem documentMeet_serializeDocument (h : Payload ts) :
    documentMeet (serializeDocument ts) (documentPlain ts) :=
  (documentMeet_serializeDocument_iff h _).mpr rfl

theorem documentMeet_supports (h : Payload ts) :
    supportsAt documentMeet (serializeDocument ts) :=
  ⟨_, documentMeet_serializeDocument h⟩

theorem documentMeet_deterministic (h : Payload ts) :
    deterministicAt documentMeet (serializeDocument ts) := fun _ _ ha hb =>
  ((documentMeet_serializeDocument_iff h _).mp ha).trans
    ((documentMeet_serializeDocument_iff h _).mp hb).symm

theorem sameResultAt_xhtml_browser (h : Payload ts) :
    sameResultAt xhtmlCommon browserDocumentCommon (serializeDocument ts) :=
  ⟨_, xhtmlCommon_serializeDocument h, browserDocumentCommon_serializeDocument h⟩

theorem browserComparison_serializeDocument (h : Payload ts) :
    browserComparison .document (serializeDocument ts) = .agree :=
  Proofs.Markup.Compare.Portable.Document.browserComparison_serializeDocument h

/-! ## The payload and the fragment results -/

theorem fragment_of_payload (h : Payload ts) : Fragment ts :=
  Proofs.Markup.Compare.Portable.Document.fragment_of_payload h

/-- The `body` of the document result is the single `fragmentMeet "body"`
result on the payload's own bytes. -/
theorem documentMeet_body_fragmentMeet (h : Payload ts) {result body : List Plain}
    (hd : documentMeet (serializeDocument ts) result) (hf : fragmentMeet "body" (serialize ts) body) :
    result = [.element "html" [] [.element "head" [] [], .element "body" [] body]] := by
  rw [(documentMeet_serializeDocument_iff h _).mp hd,
    (fragmentMeet_serialize_iff (fragment_of_payload h) body_supported _).mp hf]
  rfl

/-! ## Instances

Membership is decidable and checked by the kernel. -/

/-- Nested inline XHTML elements with text between them. -/
theorem payload_nested :
    Payload [.element "span" [.text "Hi ".toList,
      .element "abbr" [.element "kbd" [.text "Ctrl".toList]], .text " then go".toList]] := by
  decide +kernel

/-- The concrete source of a small document. -/
theorem documentSource_example :
    String.ofList (documentSource [.element "q" [.text "ok".toList]]) =
      "<html xmlns=\"http://www.w3.org/1999/xhtml\"><head></head><body><q>ok</q></body></html>" := by
  decide +kernel

/-- Its meet result. -/
theorem documentMeet_example :
    documentMeet (serializeDocument [.element "q" [.text "ok".toList]])
      [.element "html" [] [.element "head" [] [],
        .element "body" [] [.element "q" [] [.text "ok"]]]] :=
  documentMeet_serializeDocument (by decide +kernel)

/-- A custom element is a `Fragment` but not a `Payload`: it is not XHTML vocabulary. -/
theorem not_payload_custom : Fragment [.element "x-card" []] ∧ ¬ Payload [.element "x-card" []] := by
  decide +kernel

/-- `>` in text is outside the payload, so `]]>` cannot occur. -/
theorem not_payload_gt : Fragment [.text "a > b".toList] ∧ ¬ Payload [.text "a > b".toList] := by
  decide +kernel

/-- C0 controls other than tab and line feed are not XML characters. -/
theorem not_payload_control : Fragment [.text ['\x01']] ∧ ¬ Payload [.text ['\x01']] := by
  decide +kernel

/-- Nesting deeper than `maxPayloadDepth` is outside the payload. -/
theorem not_payload_deep :
    ¬ Payload (Nat.repeat (fun t => [Tree.element "span" t]) (maxPayloadDepth + 1) []) := by
  decide +kernel

end Silmaril.Markup.Compare.Portable
