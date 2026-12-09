module

public import Silmaril.Formats.Xml.Codec.Carrier.Defs
import Silmaril.Formats.Xml.Codec.Transport.Thms
import Silmaril.Formats.PER.Thms

/-! # Proofs about Document-carrier formats -/

public section

namespace Silmaril.Proofs.Formats.Xml.Codec.Carrier

open Silmaril.Formats hiding Bytes
open Silmaril.Formats.Xml
open Silmaril.Formats.Xml.Codec
open Silmaril.Formats.Transport

theorem toBytes_obj_rel (X : DocumentFormat) :
    (toBytes.obj X).rel = Xhtml.sourceThen (Silmaril.EncRel.ofDecoder parse?) X.rel := by
  funext b a
  apply propext
  change (∃ d, bytesDecoder.decode b = some d ∧ X.rel d a) ↔ ∃ d, parse? b = some d ∧ X.rel d a
  rw [bytesDecoder_decode]

/-- A relation that is the graph of a partial function has the decoder PER. -/
private theorem ofRelation_eq_decodePull {β γ : Type} (f : Xml.Bytes → Option β) (g : β → γ)
    (E : Silmaril.EncRel Xml.Bytes γ) (hE : ∀ b c, E b c ↔ ∃ x, f b = some x ∧ g x = c) :
    PER.ofRelation E = (PER.kernel g).decodePull f := by
  have hF : E.Functional := by
    intro b c c' h h'
    obtain ⟨x, hx, rfl⟩ := (hE b c).mp h
    obtain ⟨y, hy, rfl⟩ := (hE b c').mp h'
    rw [hx] at hy; cases hy; rfl
  apply PER.ext
  intro b b'
  change E.per b b' ↔ _
  rw [hF.per_eq_same]
  constructor
  · rintro ⟨c, h, h'⟩
    obtain ⟨x, hx, rfl⟩ := (hE b _).mp h
    obtain ⟨y, hy, he⟩ := (hE b' _).mp h'
    exact ⟨x, y, hx, hy, he.symm⟩
  · rintro ⟨x, y, hx, hy, he⟩
    exact ⟨g x, (hE b _).mpr ⟨x, hx, rfl⟩, (hE b' _).mpr ⟨y, hy, he.symm⟩⟩

theorem ofRelation_toBytes_identity :
    PER.ofRelation (toBytes.obj identityFormat).rel = documentBytesPER := by
  rw [documentBytesPER_eq_bytesDecoder, Decoder.pullPER, bytesDecoder_decode]
  apply ofRelation_eq_decodePull parse? id
  intro b c
  rw [toBytes_obj_rel]
  constructor
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, h.symm⟩
  · rintro ⟨d, hd, h⟩; exact ⟨d, hd, h.symm⟩

theorem ofRelation_toBytes_normalized :
    PER.ofRelation (toBytes.obj normalizedFormat).rel = documentBytesNormPER := by
  apply ofRelation_eq_decodePull parse? normalize
  intro b c
  rw [toBytes_obj_rel]
  rfl

end Silmaril.Proofs.Formats.Xml.Codec.Carrier
