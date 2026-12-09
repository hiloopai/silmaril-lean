module

public import Silmaril.Formats.Svg.Defs

/-! # Proofs about the SVG byte adapter -/

public section

namespace Silmaril.Proofs.Formats.Svg

open Silmaril.Formats
open Silmaril.Formats.Svg

theorem ofXml_ok {x : Xml.Document} {d : Document} (h : ofXml x = .ok d) :
    x.root.name = ⟨some svgNamespace, "svg"⟩ ∧ d.root = elementOf x.root ∧ d.doctype = x.doctype := by
  unfold ofXml at h
  split at h
  · rename_i hc
    cases h
    refine ⟨?_, rfl, rfl⟩
    simp only [isSvgName, Bool.and_eq_true, beq_iff_eq] at hc
    cases hname : x.root.name
    simp_all
  · cases h

theorem parse?_eq_some {bytes : Xml.Bytes} {d : Document} (h : parse? bytes = some d) :
    ∃ x, Xml.parse? bytes = some x ∧ ofXml x = .ok d := by
  unfold parse? parseWithError at h
  unfold Xml.parse?
  split at h
  · rename_i x hx
    refine ⟨x, by simp [hx, Except.toOption], ?_⟩
    cases hx' : ofXml x <;> simp_all [Except.toOption]
  · simp [Except.toOption] at h

theorem parse?_root {bytes : Xml.Bytes} {d : Document} (h : parse? bytes = some d) :
    d.root.localPart = "svg" := by
  obtain ⟨x, _, hx⟩ := parse?_eq_some h
  obtain ⟨hn, hr, _⟩ := ofXml_ok hx
  rw [hr]
  cases hroot : x.root with
  | mk q n ns as cs =>
    rw [hroot] at hn
    simp only [Xml.Element.name] at hn
    simp [elementOf, Element.localPart, hn]

end Silmaril.Proofs.Formats.Svg
