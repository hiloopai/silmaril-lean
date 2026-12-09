module

public import Silmaril.Formats.Xml.Adapter.Defs
public import Silmaril.Formats.Parser.Thms
import Silmaril.Proofs.Formats.Xml.Adapter

/-! # Facts about the XML and SVG parser objects

Acceptance is exactly success of `Xml.parseWithError`; the relation is
functional; byte strings rejected by the decoder or by a well-formedness or
namespace constraint have no parse; the SVG relation is the relational image
of the XML relation along `svgOfXml`; and the plain projection is a parser
morphism exact on accepted inputs. The examples are kernel-checked
(`decide +kernel`). -/

public section

namespace Silmaril.Formats.Xml.Adapter

open Silmaril.Formats.Parser

theorem xmlRel_iff (bytes : Bytes) (d : Document) : xmlRel bytes d ↔ parse? bytes = some d :=
  Iff.rfl

theorem xmlRel_functional : Functional xmlRel := partial_functional parse?

theorem svgRel_functional : Functional svgRel := partial_functional Svg.parse?

theorem accepts_xmlRel_iff_isSome (bytes : Bytes) : accepts xmlRel bytes ↔ (parse? bytes).isSome := by
  simp only [Option.isSome_iff_exists]; rfl

/-- Acceptance is exactly success of the error-reporting parser. -/
theorem accepts_xmlRel_iff_ok (bytes : Bytes) :
    accepts xmlRel bytes ↔ ∃ d, parseWithError bytes = .ok d :=
  Proofs.Formats.Xml.Adapter.accepts_xmlRel_iff_ok bytes

/-- Every reported error (decoding, well-formedness, namespaces, limits) is a rejection. -/
theorem not_accepts_xmlRel_of_error {bytes : Bytes} {e : Error}
    (h : parseWithError bytes = .error e) : ¬ accepts xmlRel bytes :=
  Proofs.Formats.Xml.Adapter.not_accepts_xmlRel_of_error h

/-- A UTF-16 big-endian byte order mark is rejected, whatever follows. -/
theorem not_accepts_utf16be (rest : Bytes) : ¬ accepts xmlRel (0xFE :: 0xFF :: rest) :=
  not_accepts_xmlRel_of_error (e := ⟨.unsupportedEncoding "UTF-16", 0⟩) rfl

/-- A UTF-16 little-endian byte order mark is rejected, whatever follows. -/
theorem not_accepts_utf16le (rest : Bytes) : ¬ accepts xmlRel (0xFF :: 0xFE :: rest) :=
  not_accepts_xmlRel_of_error (e := ⟨.unsupportedEncoding "UTF-16", 0⟩) rfl

/-- SVG is read as XML: the SVG relation is exactly the relational image of
    the XML relation along `svgOfXml`. -/
theorem svgRel_eq_relMap : svgRel = relMap svgOfXml xmlRel :=
  Proofs.Formats.Xml.Adapter.svgRel_eq_relMap

/-- Every SVG input is an XML input. -/
theorem accepts_xmlRel_of_svgRel {bytes : Bytes} (h : accepts svgRel bytes) :
    accepts xmlRel bytes := by
  rw [svgRel_eq_relMap] at h
  obtain ⟨_, x, hx, _⟩ := h
  exact ⟨x, hx⟩

/-- The plain projection of the root as a morphism of the parser category. -/
def plainHom : xmlParserObj ⟶ xmlPlainObj :=
  ParserObj.mapHom (fun d : Document => plainOf d.root) (map_sound _ xmlRel)

theorem plainHom_exactOnAccepted : ExactOnAccepted plainHom :=
  exact_implies_exactOnAccepted plainHom (map_exact _ xmlRel)

/-! ## Kernel-checked witnesses -/

theorem accepts_element :
    (parse? "<a b='c'>d</a>".toUTF8.toList).map (fun d => plainOf d.root) =
      some (.element "a" [("b", "c")] [.text "d"]) := by decide +kernel

/-- An empty-element tag and a start/end pair have the same projection. -/
theorem accepts_empty_element :
    (parse? "<a><br/><br></br></a>".toUTF8.toList).map (fun d => plainOf d.root) =
      some (.element "a" [] [.element "br" [] [], .element "br" [] []]) := by decide +kernel

/-- Namespaces: the plain projection keeps names as written and drops declarations,
    so it leaves `PlainFragment`. -/
theorem accepts_namespaced :
    (parse? "<p:a xmlns:p='urn:x' p:b='1'/>".toUTF8.toList).map
        (fun d => (plainOf d.root, PlainFragment d.root, d.root.name)) =
      some (.element "p:a" [("p:b", "1")] [], false, ⟨some "urn:x", "a"⟩) := by decide +kernel

theorem fragment_plain_document :
    (parse? "<?xml version='1.0'?><a x='1'>t<![CDATA[<]]></a>".toUTF8.toList).map
        (fun d => (DocumentInFragment d, plainOf d.root)) =
      some (true, .element "a" [("x", "1")] [.text "t", .text "<"]) := by decide +kernel

theorem rejects_undeclared_prefix : ¬ accepts xmlRel "<p:a/>".toUTF8.toList := by
  rw [accepts_xmlRel_iff_isSome]; decide +kernel

theorem rejects_mixed_case_end_tag : ¬ accepts xmlRel "<A></a>".toUTF8.toList := by
  rw [accepts_xmlRel_iff_isSome]; decide +kernel

theorem rejects_two_roots : ¬ accepts xmlRel "<a/><b/>".toUTF8.toList := by
  rw [accepts_xmlRel_iff_isSome]; decide +kernel

theorem rejects_text_only : ¬ accepts xmlRel "hello".toUTF8.toList := by
  rw [accepts_xmlRel_iff_isSome]; decide +kernel

theorem rejects_duplicate_attribute : ¬ accepts xmlRel "<a x='1' x='2'/>".toUTF8.toList := by
  rw [accepts_xmlRel_iff_isSome]; decide +kernel

theorem svg_accepts_use :
    accepts svgRel "<svg xmlns='http://www.w3.org/2000/svg'><use href='#i'/></svg>".toUTF8.toList := by
  have : (Svg.parse? "<svg xmlns='http://www.w3.org/2000/svg'><use href='#i'/></svg>".toUTF8.toList).isSome := by
    decide +kernel
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp this
  exact ⟨s, hs⟩

/-- XML accepts `<svg/>`, SVG does not: the root is in no namespace. -/
theorem svg_rejects_no_namespace :
    accepts xmlRel "<svg/>".toUTF8.toList ∧ ¬ accepts svgRel "<svg/>".toUTF8.toList := by
  refine ⟨?_, ?_⟩
  · rw [accepts_xmlRel_iff_isSome]; decide +kernel
  · rintro ⟨s, hs⟩
    have : (Svg.parse? "<svg/>".toUTF8.toList).isNone := by decide +kernel
    change Svg.parse? _ = some s at hs
    rw [hs] at this
    cases this

end Silmaril.Formats.Xml.Adapter
