module

public import Silmaril.Proofs.Markup.Compare.Portable.Document.Xml
public import Silmaril.Proofs.Markup.Compare.Portable.Document.Browser

/-! # Agreement of the XML, XHTML and browser parsers on portable documents

The XHTML profile accepts `xmlDocument ts`, all three projections give
`documentPlain ts`, and so the bytes lie in the comparison leaf's
`documentMeet` with that single result. -/

public section

namespace Silmaril.Proofs.Markup.Compare.Portable.Document

open Silmaril.Markup.Compare
open Silmaril.Markup.Compare.Portable
open Silmaril.Proofs.Markup.Compare.Portable
open Silmaril.Formats.Xml.Adapter

theorem fragment_of_payload {ts : List Tree} (h : Payload ts) : Fragment ts :=
  forestOk_of_doc false ts h.1

theorem nodesValid_xmlNodes : ∀ (b : Bool) (ts : List Tree), docForestOk b ts = true →
    Silmaril.Formats.Xhtml.nodesValid (xmlNodes ts) = true
  | _, [], _ => by simp [xmlNodes, Silmaril.Formats.Xhtml.nodesValid]
  | b, .text cs :: ts, h => by
      obtain ⟨_, _, _, hts⟩ := docText_of_ok h
      simp [xmlNodes, xmlNode, Silmaril.Formats.Xhtml.nodesValid, nodesValid_xmlNodes true ts hts]
  | b, .element n cs :: ts, h => by
      obtain ⟨hn, hcs, hts⟩ := docElement_of_ok h
      simp only [DocTag, Bool.and_eq_true, List.contains_iff_mem] at hn
      simp [xmlNodes, xmlNode, Silmaril.Formats.Xhtml.nodesValid,
        Silmaril.Formats.Xhtml.elementValid, Silmaril.Formats.Xhtml.isXhtmlName,
        Silmaril.Formats.Xhtml.isVocabularyName, hn.2, nodesValid_xmlNodes false cs hcs,
        nodesValid_xmlNodes false ts hts]
termination_by _ ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem documentValid_xmlDocument {ts : List Tree} (h : Payload ts) :
    Silmaril.Formats.Xhtml.documentValid (xmlDocument ts) = true := by
  have := nodesValid_xmlNodes false ts h.1
  simp [xmlDocument, Silmaril.Formats.Xhtml.documentValid, Silmaril.Formats.Xhtml.rootValid,
    Silmaril.Formats.Xhtml.elementValid, Silmaril.Formats.Xhtml.nodesValid,
    Silmaril.Formats.Xhtml.isXhtmlName, Silmaril.Formats.Xhtml.isVocabularyName, this]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;> first | rfl | decide

theorem plainNodes_xmlNodes : ∀ ts : List Tree, plainNodes (xmlNodes ts) = plainList ts
  | [] => by simp [xmlNodes, plainNodes, plainList]
  | .text cs :: ts => by
      simp [xmlNodes, xmlNode, plainNodes, plainList, plain, plainNodes_xmlNodes ts]
  | .element n cs :: ts => by
      simp [xmlNodes, xmlNode, plainNodes, plainOf, qnameString, plainList, plain,
        plainNodes_xmlNodes cs, plainNodes_xmlNodes ts]
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)

theorem xmlProj_xmlDocument (ts : List Tree) : xmlProj (xmlDocument ts) = documentPlain ts := by
  simp [xmlProj, xmlDocument, plainOf, plainNodes, qnameString, documentPlain,
    plainNodes_xmlNodes]

theorem browserProj_browserDocument (ts : List Tree) :
    browserProj (browserDocument ts) = documentPlain ts := by
  simp [browserProj, browserDocument, ofBrowserList, ofBrowser, browserAttribute, documentPlain,
    ofBrowserList_browserNodes]

theorem xmlCommon_serializeDocument {ts : List Tree} (h : Payload ts) :
    xmlCommon (serializeDocument ts) (documentPlain ts) :=
  ⟨_, parse?_serializeDocument h, xmlProj_xmlDocument ts⟩

theorem xhtmlCommon_serializeDocument {ts : List Tree} (h : Payload ts) :
    xhtmlCommon (serializeDocument ts) (documentPlain ts) :=
  ⟨_, ⟨_, parse?_serializeDocument h, rfl, documentValid_xmlDocument h⟩, xmlProj_xmlDocument ts⟩

theorem browserDocumentCommon_serializeDocument {ts : List Tree} (h : Payload ts) :
    browserDocumentCommon (serializeDocument ts) (documentPlain ts) :=
  ⟨_, parseBytes_serializeDocument h, browserProj_browserDocument ts⟩

theorem documentMeet_serializeDocument_iff {ts : List Tree} (h : Payload ts)
    (result : List Plain) :
    documentMeet (serializeDocument ts) result ↔ result = documentPlain ts := by
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, _⟩
    change Silmaril.Formats.Xml.parse? (serializeDocument ts) = some d at hd
    rw [parse?_serializeDocument h] at hd
    cases hd
    exact xmlProj_xmlDocument ts
  · rintro rfl
    exact ⟨xmlCommon_serializeDocument h, xhtmlCommon_serializeDocument h,
      browserDocumentCommon_serializeDocument h⟩

theorem browserComparison_serializeDocument {ts : List Tree} (h : Payload ts) :
    browserComparison .document (serializeDocument ts) = .agree := by
  simp only [browserComparison, parse?_serializeDocument h, parseBytes_serializeDocument h,
    xmlProj_xmlDocument, browserProj_browserDocument]
  simp

end Silmaril.Proofs.Markup.Compare.Portable.Document
