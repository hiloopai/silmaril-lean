module

public import Silmaril.Formats.Xhtml.Defs

@[expose] public section

namespace Silmaril.Formats.Xhtml

open Silmaril
open Silmaril.Formats.Xml

theorem relation_functional : relation.Functional := by
  intro source a b ha hb
  exact ha.1.symm.trans hb.1

theorem sourceThen_assoc {σ α β : Type} (source : SourceRel σ)
    (format : XmlFormatRel α) (next : EncRel α β) :
    EncRel.comp (sourceThen source format) next = sourceThen source (EncRel.comp format next) := by
  apply EncRel.ext
  intro s b
  constructor
  · rintro ⟨a, ⟨d, hs, hd⟩, ha⟩
    exact ⟨d, hs, ⟨a, hd, ha⟩⟩
  · rintro ⟨d, hs, ⟨a, hd, ha⟩⟩
    exact ⟨a, ⟨d, hs, hd⟩, ha⟩

theorem sourceThen_relation_iff {σ : Type} (source : SourceRel σ)
    (s : σ) (x : Xml.Document) :
    sourceThen source relation s x ↔ source s x ∧ documentValid x = true := by
  constructor
  · rintro ⟨d, hs, h⟩
    exact ⟨h.1 ▸ hs, h.2⟩
  · intro hs
    exact ⟨x, hs.1, rfl, hs.2⟩

theorem sourceThen_relation_le {σ : Type} (source : SourceRel σ) :
    sourceThen source relation ≤ source := by
  intro s x h
  obtain ⟨d, hs, hd, _⟩ := h
  exact hd ▸ hs

theorem bytesRelation_iff (bytes : Xml.Bytes) (x : Xml.Document) :
    bytesRelation bytes x ↔ Xml.parse? bytes = some x ∧ documentValid x = true := by
  constructor
  · rintro ⟨d, hp, rfl, hv⟩
    exact ⟨hp, hv⟩
  · rintro ⟨hp, hv⟩
    exact ⟨x, hp, rfl, hv⟩

theorem bytesRelation_le_xml : bytesRelation ≤ EncRel.ofDecoder Xml.parse? := by
  intro bytes x h
  obtain ⟨d, hp, hd, _⟩ := h
  exact hd ▸ hp

theorem svgBytesRelation_accepts_xml {bytes : Xml.Bytes} {s : Svg.Document}
    (h : svgBytesRelation bytes s) : ∃ d, EncRel.ofDecoder Xml.parse? bytes d := by
  obtain ⟨d, hp, _⟩ := h
  exact ⟨d, hp⟩

theorem fromXml_some (d : Xml.Document) (h : documentValid d = true) :
    fromXml d = some ⟨d, h⟩ := by
  simp [fromXml, h]

theorem documentValid_root (d : Xml.Document) :
    documentValid d = true → d.root.name.localPart = "html" := by
  intro h
  have hr : rootValid d = true := (Bool.and_eq_true_iff.mp h).1
  have hn : d.root.name.localPart == "html" := (Bool.and_eq_true_iff.mp hr).1
  exact beq_iff_eq.mp hn

end Silmaril.Formats.Xhtml
