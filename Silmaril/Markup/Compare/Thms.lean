module

public import Silmaril.Markup.Compare.Defs
public import Silmaril.Formats.Parser.Thms
public import Silmaril.Markup.Html.Thms
import Silmaril.Proofs.Markup.Compare

/-! # Facts about the XML/HTML comparison

General statements: the executable check `agree?` decides `Agree`, agreement
excludes every form of divergence, and agreement lands in `agreeRel`, which
is functional and has fixed-AST morphisms to both projected parsers. The
witnesses below are kernel-checked (`decide +kernel`); each one names the
behaviour it records. -/

public section

namespace Silmaril.Markup.Compare

open Silmaril.Formats.Parser
open Silmaril.Formats.Xml.Adapter

theorem xhtmlRel_functional : Functional xhtmlRel := by
  intro bytes x y hx hy
  obtain ⟨d, hp, hd, _⟩ := hx
  obtain ⟨d', hp', hd', _⟩ := hy
  have hdd : d = d' := Option.some.inj (hp.symm.trans hp')
  subst x
  subst y
  exact hdd

theorem browserOutcomeRel_functional (context :
    Silmaril.Parse.Html.Browser.InputContext) :
    Functional (browserOutcomeRel context) := by
  intro bytes a b ha hb
  exact ha.symm.trans hb

theorem browserRel_functional (context :
    Silmaril.Parse.Html.Browser.InputContext) :
    Functional (browserRel context) := by
  intro bytes a b ha hb
  have h : Silmaril.Parse.Html.Browser.Outcome.parsed a =
      Silmaril.Parse.Html.Browser.Outcome.parsed b := ha.symm.trans hb
  cases h
  rfl

theorem agree_iff_agree? (bytes : Silmaril.Formats.Xml.Bytes) : Agree bytes ↔ agree? bytes = true :=
  Proofs.Markup.Compare.agree_iff_agree? bytes

theorem outcome_agree_iff (bytes : Silmaril.Formats.Xml.Bytes) : outcome bytes = .agree ↔ Agree bytes :=
  Proofs.Markup.Compare.outcome_agree_iff bytes

theorem diverges_of_outcome {bytes : Silmaril.Formats.Xml.Bytes}
    (h : outcome bytes = .different ∨ outcome bytes = .xmlOnly ∨ outcome bytes = .htmlOnly) :
    Diverges bytes :=
  Proofs.Markup.Compare.diverges_of_outcome h

/-- Agreement and divergence are exclusive (both parsers are functional). -/
theorem agree_not_diverges {bytes : Silmaril.Formats.Xml.Bytes} (h : Agree bytes) : ¬ Diverges bytes :=
  Proofs.Markup.Compare.agree_not_diverges h

theorem accepts_agreeRel_of_agree {bytes : Silmaril.Formats.Xml.Bytes} (h : Agree bytes) :
    accepts agreeRel bytes :=
  Proofs.Markup.Compare.accepts_agreeRel_of_agree h

theorem agreeRel_functional : Functional agreeRel :=
  Proofs.Markup.Compare.agreeRel_functional

theorem xhtml_browser_agree :
    browserComparison .document
      "<html xmlns='http://www.w3.org/1999/xhtml'><head></head><body><p>x</p></body></html>".toUTF8.toList =
      .agree := by decide +kernel

theorem xml_browser_implicit_nodes_differ :
    browserComparison .document "<a/>".toUTF8.toList = .different := by decide +kernel

theorem html_browser_fragment_agree :
    htmlBrowserComparison (.fragment "body") "<p>x</p>".toUTF8.toList = .agree := by decide +kernel

theorem browser_unsupported_table :
    browserComparison .document "<table>".toUTF8.toList =
      .browserUnsupported .table := by decide +kernel

theorem browser_unsupported_raw_text :
    browserComparison .document "<script>x</script>".toUTF8.toList =
      .browserUnsupported (.rawText "script") := by decide +kernel

theorem browser_unsupported_foreign_content :
    browserComparison .document "<svg/>".toUTF8.toList =
      .browserUnsupported (.foreignContent "svg") := by decide +kernel

theorem browser_fragment_context_is_explicit :
    htmlBrowserComparison (.fragment "td") "<p>x</p>".toUTF8.toList =
      .browserUnsupported (.fragmentContext "td") := by decide +kernel

/-- `agreeRel` is included in the projected XML parser. -/
def agreeToXml : agreeRel ⟶ xmlCommon := fixed_hom_of_le fun _ _ h => h.1

/-- `agreeRel` is included in the projected HTML parser. -/
def agreeToHtml : agreeRel ⟶ htmlCommon := fixed_hom_of_le fun _ _ h => h.2

/-! ## Agreement witnesses -/

theorem agree_element : Agree "<a b='c'>d</a>".toUTF8.toList :=
  (outcome_agree_iff _).mp (by decide +kernel)

theorem agree_nested : Agree "<main><a href='next.html'>Next</a></main>".toUTF8.toList :=
  (outcome_agree_iff _).mp (by decide +kernel)

/-- Empty-element tags and start/end pairs agree. -/
theorem agree_empty_element : Agree "<p><br/><br></br></p>".toUTF8.toList :=
  (outcome_agree_iff _).mp (by decide +kernel)

/-- Upper case is kept by both bounded parsers (WHATWG HTML would lowercase it). -/
theorem agree_upper_case : Agree "<A X='1'>t</A>".toUTF8.toList :=
  (outcome_agree_iff _).mp (by decide +kernel)

/-- An `svg` element with no namespace agrees as plain markup. It is not SVG:
    `Xml.Adapter.svg_rejects_no_namespace`. -/
theorem agree_svg_plain : Agree "<svg><use href='#icon'/></svg>".toUTF8.toList :=
  (outcome_agree_iff _).mp (by decide +kernel)

/-! ## Divergence witnesses -/

/-- Casing: a mixed-case end tag is rejected by both. The bounded HTML parser
    is case-sensitive, unlike the WHATWG tokenizer. -/
theorem casing_mismatch_neither : outcome "<A></a>".toUTF8.toList = .neither := by decide +kernel

/-- Namespaces: both accept, but HTML keeps `xmlns:p` as an ordinary attribute
    while XML resolves the declaration and drops it, so the projections differ. -/
theorem namespace_outside_fragment :
    outcome "<p:a xmlns:p='urn:x'/>".toUTF8.toList = .different ∧ ¬ Agree "<p:a xmlns:p='urn:x'/>".toUTF8.toList :=
  ⟨by decide +kernel, fun h => by
    have := (outcome_agree_iff _).mpr h
    revert this; decide +kernel⟩

/-- Namespaces: the projections coincide on `xml:lang`, but XML gives it the
    expanded name in the XML namespace, so it lies outside the fragment and is
    not counted as agreement. This is why `Corresponds` requires `DocumentInFragment`. -/
theorem xml_lang_same_shape_outside_fragment :
    outcome "<a xml:lang='en'/>".toUTF8.toList = .sameShapeOutsideFragment := by decide +kernel

/-- Namespaces: an undeclared prefix is an XML error and an ordinary HTML name. -/
theorem undeclared_prefix_htmlOnly : Diverges "<p:a/>".toUTF8.toList :=
  diverges_of_outcome (.inr (.inr (by decide +kernel)))

/-- Well-formedness: a duplicate attribute is rejected only by XML. -/
theorem duplicate_attribute_htmlOnly : Diverges "<a x='1' x='2'/>".toUTF8.toList :=
  diverges_of_outcome (.inr (.inr (by decide +kernel)))

/-- HTML tolerance: a fragment with two top-level elements. -/
theorem two_roots_htmlOnly : Diverges "<a/><b/>".toUTF8.toList :=
  diverges_of_outcome (.inr (.inr (by decide +kernel)))

/-- HTML tolerance: a text-only fragment. -/
theorem text_only_htmlOnly : Diverges "hello".toUTF8.toList :=
  diverges_of_outcome (.inr (.inr (by decide +kernel)))

/-- References: XML decodes `&amp;` to `&`, the bounded HTML parser keeps it literally. -/
theorem entity_different : Diverges "<a>&amp;</a>".toUTF8.toList :=
  diverges_of_outcome (.inl (by decide +kernel))

/-- References: `&nbsp;` is undeclared in XML and literal text in bounded HTML. -/
theorem undeclared_entity_htmlOnly : Diverges "<a>&nbsp;</a>".toUTF8.toList :=
  diverges_of_outcome (.inr (.inr (by decide +kernel)))

/-- Whitespace after the root is dropped by XML and kept as text by HTML. -/
theorem trailing_whitespace_different : Diverges "<a/>\n".toUTF8.toList :=
  diverges_of_outcome (.inl (by decide +kernel))

/-- XML-only syntax: the XML declaration. -/
theorem xml_declaration_xmlOnly : Diverges "<?xml version='1.0'?><a/>".toUTF8.toList :=
  diverges_of_outcome (.inr (.inl (by decide +kernel)))

/-- XML-only syntax: comments (outside the bounded HTML grammar). -/
theorem comment_xmlOnly : Diverges "<a><!--c--></a>".toUTF8.toList :=
  diverges_of_outcome (.inr (.inl (by decide +kernel)))

/-- XML-only syntax: CDATA sections. -/
theorem cdata_xmlOnly : Diverges "<a><![CDATA[x]]></a>".toUTF8.toList :=
  diverges_of_outcome (.inr (.inl (by decide +kernel)))

/-- Both reject an unquoted attribute value. -/
theorem unquoted_attribute_neither : outcome "<img src=x/>".toUTF8.toList = .neither := by decide +kernel

end Silmaril.Markup.Compare
